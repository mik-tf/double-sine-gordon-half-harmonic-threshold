#!/usr/bin/env python3
"""
Strict exact-rational outward-rounding checker for all decimal intervals in
results/cert_output.txt and paper.md (Table 1, Table 2, and Theorem 1).

Parses IEEE-754 hex floats via float.fromhex -> Fraction.from_float, parses
106-bit DD intervals (m.hi + m.lo +/- r) exactly in Fraction, parses decimal
intervals via Decimal -> Fraction, and asserts ZERO inward decimal endpoints.
"""

import argparse
import os
import re
import sys
from decimal import Decimal
from fractions import Fraction

ROOT_DIR = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
CERT_PATH = os.path.join(ROOT_DIR, "results", "cert_output.txt")
PAPER_PATH = os.path.join(ROOT_DIR, "paper.md")


def hex_to_frac(h: str) -> Fraction:
    return Fraction.from_float(float.fromhex(h.strip()))


def dec_to_frac(s: str) -> Fraction:
    return Fraction(Decimal(s.strip()))


def dd_to_frac_bounds(mhi_hex: str, mlo_hex: str, r_hex: str):
    m = hex_to_frac(mhi_hex) + hex_to_frac(mlo_hex)
    r = hex_to_frac(r_hex)
    return m - r, m + r


def check_outward_pair(name: str, d_lo_str: str, d_hi_str: str, ex_lo: Fraction, ex_hi: Fraction):
    d_lo = dec_to_frac(d_lo_str)
    d_hi = dec_to_frac(d_hi_str)
    if d_lo > ex_lo:
        raise AssertionError(
            f"INWARD LOWER ENDPOINT in {name}: decimal {d_lo_str} ({float(d_lo):.17e}) > exact {float(ex_lo):.17e}"
        )
    if d_hi < ex_hi:
        raise AssertionError(
            f"INWARD UPPER ENDPOINT in {name}: decimal {d_hi_str} ({float(d_hi):.17e}) < exact {float(ex_hi):.17e}"
        )


def check_outward_lower(name: str, d_lo_str: str, ex_lo: Fraction):
    d_lo = dec_to_frac(d_lo_str)
    if d_lo > ex_lo:
        raise AssertionError(
            f"INWARD LOWER BOUND in {name}: decimal {d_lo_str} > exact {float(ex_lo):.17e}"
        )


def check_outward_upper(name: str, d_hi_str: str, ex_hi: Fraction):
    d_hi = dec_to_frac(d_hi_str)
    if d_hi < ex_hi:
        raise AssertionError(
            f"INWARD UPPER BOUND in {name}: decimal {d_hi_str} < exact {float(ex_hi):.17e}"
        )


def split_md_row(line: str):
    """Split a Markdown pipe-table line outside inline $...$ math spans."""
    s = line.strip()
    if not (s.startswith("|") and s.endswith("|")):
        return None
    cells = []
    cur = []
    in_math = False
    i = 1
    end = len(s) - 1
    while i < end:
        ch = s[i]
        if ch == "\\" and i + 1 < end:
            cur.append(ch)
            cur.append(s[i + 1])
            i += 2
            continue
        if ch == "$":
            in_math = not in_math
            cur.append(ch)
        elif ch == "|" and not in_math:
            cells.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def parse_dec_interval(cell: str):
    """Parse '$[lo,$ $hi]$' or '$[lo,$ $hi]\\times 10^{exp}$' into (s_lo, s_hi)."""
    m = re.fullmatch(
        r"\$\[([+-]?[0-9.]+),\$\s*\$([+-]?[0-9.]+)\](?:\\times 10\^\{([+-]?\d+)\})?\$",
        cell.strip(),
    )
    if not m:
        raise AssertionError(f"Unrecognized Table 1 decimal interval cell: {cell!r}")
    lo, hi, exp = m.group(1), m.group(2), m.group(3)
    return (f"{lo}e{exp}" if exp else lo), (f"{hi}e{exp}" if exp else hi)


def parse_hex_cell(cell: str) -> str:
    m = re.fullmatch(r"`(-?0x[0-9a-fA-F.p+-]+)`", cell.strip())
    if not m:
        raise AssertionError(f"Unrecognized Table 2 hex cell: {cell!r}")
    return m.group(1)


def verify_paper_text(paper: str, cert_data: dict) -> int:
    """Verify paper.md Eq (6), Eq (7), Table 1 (all 9 rows), and Table 2 (all 8 rows)."""
    checked = 0

    # Eq (6): 20d bracket \subset outer decimal bracket \subset binary64 hex bracket
    m6 = re.search(
        r"\$\$(?:\\begin\{aligned\}\s*)?R_\*\s*(?:&)?\\in\s*\[([+-]?[0-9.]+),\\;\s*([+-]?[0-9.]+)\]\s*"
        r"(?:\\\\\s*(?:&)?)?\\subset\s*\[([+-]?[0-9.]+),\\;\s*([+-]?[0-9.]+)\]\s*"
        r"(?:\\\\\s*(?:&)?)?\\subset\s*\[\s*\\mathtt\{((?:[^{}]|\{[^{}]*\})+)\},\\;\s*\\mathtt\{((?:[^{}]|\{[^{}]*\})+)\}\s*\]\s*(?:\\end\{aligned\}\s*)?\\tag\{6\}\$\$",
        paper,
        re.DOTALL,
    )
    if not m6:
        raise AssertionError("Missing or unparsed paper.md Eq (6)")
    eq6_20d_lo, eq6_20d_hi = m6.group(1), m6.group(2)
    eq6_out_lo, eq6_out_hi = m6.group(3), m6.group(4)
    eq6_hex_lo = m6.group(5).replace("{-}", "-")
    eq6_hex_hi = m6.group(6).replace("{-}", "-")
    if (eq6_out_lo, eq6_out_hi) != (cert_data["dbl"]["R_lo_str"], cert_data["dbl"]["R_hi_str"]):
        raise AssertionError(f"paper.md Eq (6) outer decimal mismatch vs C archive: {(eq6_out_lo, eq6_out_hi)}")
    if (eq6_20d_lo, eq6_20d_hi) != (cert_data["20d"]["R_lo_str"], cert_data["20d"]["R_hi_str"]):
        raise AssertionError(f"paper.md Eq (6) 20d decimal mismatch vs C archive: {(eq6_20d_lo, eq6_20d_hi)}")
    if (eq6_hex_lo, eq6_hex_hi) != (cert_data["dbl"]["R_bin64_lo_str"], cert_data["dbl"]["R_bin64_hi_str"]):
        raise AssertionError(f"paper.md Eq (6) hex mismatch vs C archive: {(eq6_hex_lo, eq6_hex_hi)}")
    f_hlo, f_hhi = hex_to_frac(eq6_hex_lo), hex_to_frac(eq6_hex_hi)
    f_olo, f_ohi = dec_to_frac(eq6_out_lo), dec_to_frac(eq6_out_hi)
    f_20lo, f_20hi = dec_to_frac(eq6_20d_lo), dec_to_frac(eq6_20d_hi)
    if not (f_hlo <= f_olo < f_20lo < f_20hi < f_ohi <= f_hhi):
        raise AssertionError("paper.md Eq (6) containment ordering failed")
    checked += 1

    # Eq (7): narrow slope \subset outer slope < 0 and exact hex bounds (with {-})
    m7 = re.search(
        r"\\left\.\\frac\{d\\omega_D\^2\}\{dR\}\\right\|\_\{R=R_\*\}\s*"
        r"(?:&)?\\in\s*\[([+-]?[0-9.]+),\\;\s*([+-]?[0-9.]+)\]\s*"
        r"(?:\\\\\s*(?:&)?)?\\subset\s*\[([+-]?[0-9.]+),\\;\s*([+-]?[0-9.]+)\]\s*<\s*0\s*(?:\\end\{aligned\}\s*)?\\tag\{7\}"
        r".*?exact IEEE-754 hexadecimal bounds\s*\$+\[\\mathtt\{((?:[^{}]|\{[^{}]*\})+)\},\\;\s*\\mathtt\{((?:[^{}]|\{[^{}]*\})+)\}\]\.?\$+",
        paper,
        re.DOTALL,
    )
    if not m7:
        raise AssertionError("Missing or unparsed paper.md Eq (7) slope or hex bounds")
    s7_lo, s7_hi = m7.group(1), m7.group(2)
    s7_out_lo, s7_out_hi = m7.group(3), m7.group(4)
    s7_hlo = m7.group(5).replace("{-}", "-")
    s7_hhi = m7.group(6).replace("{-}", "-")
    c20 = cert_data["20d"]
    if (s7_hlo, s7_hhi) != (c20["slope_hex_lo"], c20["slope_hex_hi"]):
        raise AssertionError(f"paper.md Eq (7) hex mismatch vs C archive: {(s7_hlo, s7_hhi)} != {(c20['slope_hex_lo'], c20['slope_hex_hi'])}")
    check_outward_pair("paper.md Eq(7) slope narrow vs C hex", s7_lo, s7_hi, hex_to_frac(s7_hlo), hex_to_frac(s7_hhi))
    check_outward_pair("paper.md Eq(7) slope narrow vs C DD", s7_lo, s7_hi, c20["slope_dd_lo"], c20["slope_dd_hi"])
    check_outward_pair("paper.md Eq(7) slope outer vs narrow", s7_out_lo, s7_out_hi, dec_to_frac(s7_lo), dec_to_frac(s7_hi))
    checked += 2

    # Parse Markdown pipe rows outside $...$ math spans (preserves | inside $d\omega_D^2/dR|_{R_*}$)
    t1_map = {}
    t2_map = {}
    for line in paper.splitlines():
        cells = split_md_row(line)
        if not cells or len(cells) != 3:
            continue
        lbl = cells[0]
        if lbl in ("Quantity", ":---------------", ":--"):
            continue
        if cells[1].startswith("$["):
            t1_map[lbl] = parse_dec_interval(cells[1])
        elif cells[1].startswith("`"):
            t2_map[lbl] = (parse_hex_cell(cells[1]), parse_hex_cell(cells[2]))

    expected_t1 = [
        "$R_*$ (outer, $X_*=24$)",
        "$R_*$ (20d, $X_*=30$)",
        "$v(24; R_{\\mathrm{lo}}^{\\mathrm{dbl}})$",
        "$v'(24; R_{\\mathrm{lo}}^{\\mathrm{dbl}})$",
        "$v(24; R_{\\mathrm{hi}}^{\\mathrm{dbl}})$",
        "$v(30; R_{\\mathrm{lo}}^{\\mathrm{20d}})$",
        "$v'(30; R_{\\mathrm{lo}}^{\\mathrm{20d}})$",
        "$v(30; R_{\\mathrm{hi}}^{\\mathrm{20d}})$",
        "$d\\omega_D^2/dR|_{R_*}$",
    ]
    expected_t2 = [
        "$R_*$ (outer bin64 bracket)",
        "$v(24; R_{\\mathrm{lo}}^{\\mathrm{dbl}})$",
        "$v'(24; R_{\\mathrm{lo}}^{\\mathrm{dbl}})$",
        "$v(24; R_{\\mathrm{hi}}^{\\mathrm{dbl}})$",
        "$v(30; R_{\\mathrm{lo}}^{\\mathrm{20d}})$",
        "$v'(30; R_{\\mathrm{lo}}^{\\mathrm{20d}})$",
        "$v(30; R_{\\mathrm{hi}}^{\\mathrm{20d}})$",
        "$d\\omega_D^2/dR|_{R_*}$",
    ]
    missing_t1 = [k for k in expected_t1 if k not in t1_map]
    missing_t2 = [k for k in expected_t2 if k not in t2_map]
    if missing_t1:
        raise AssertionError(f"Missing Table 1 rows in paper.md: {missing_t1}")
    if missing_t2:
        raise AssertionError(f"Missing Table 2 rows in paper.md: {missing_t2}")

    # Direct C archive comparison for Table 1 R_* rows & Table 2 R_* row
    t2_r_lo, t2_r_hi = t2_map["$R_*$ (outer bin64 bracket)"]
    if (t2_r_lo, t2_r_hi) != (cert_data["dbl"]["R_bin64_lo_str"], cert_data["dbl"]["R_bin64_hi_str"]):
        raise AssertionError("paper.md Table 2 R_* bin64 mismatch vs C archive")
    t1_r_out_lo, t1_r_out_hi = t1_map["$R_*$ (outer, $X_*=24$)"]
    if (t1_r_out_lo, t1_r_out_hi) != (cert_data["dbl"]["R_lo_str"], cert_data["dbl"]["R_hi_str"]):
        raise AssertionError("paper.md Table 1 outer R_* mismatch vs C archive")
    if not (hex_to_frac(t2_r_lo) <= dec_to_frac(t1_r_out_lo) < dec_to_frac(t1_r_out_hi) <= hex_to_frac(t2_r_hi)):
        raise AssertionError("paper.md Table 1 outer R_* not enclosed by Table 2 bin64 bracket")
    checked += 1

    t1_r20_lo, t1_r20_hi = t1_map["$R_*$ (20d, $X_*=30$)"]
    if (t1_r20_lo, t1_r20_hi) != (cert_data["20d"]["R_lo_str"], cert_data["20d"]["R_hi_str"]):
        raise AssertionError("paper.md Table 1 20d R_* mismatch vs C archive")
    checked += 1

    # Direct C archive + Table 1 vs Table 2 outward check for all remaining 7 paired rows (including slope!)
    cert_pairs = {
        "$v(24; R_{\\mathrm{lo}}^{\\mathrm{dbl}})$": cert_data["dbl"]["v_lo"],
        "$v'(24; R_{\\mathrm{lo}}^{\\mathrm{dbl}})$": cert_data["dbl"]["vp_lo"],
        "$v(24; R_{\\mathrm{hi}}^{\\mathrm{dbl}})$": cert_data["dbl"]["v_hi"],
        "$v(30; R_{\\mathrm{lo}}^{\\mathrm{20d}})$": cert_data["20d"]["v_lo"],
        "$v'(30; R_{\\mathrm{lo}}^{\\mathrm{20d}})$": cert_data["20d"]["vp_lo"],
        "$v(30; R_{\\mathrm{hi}}^{\\mathrm{20d}})$": cert_data["20d"]["v_hi"],
        "$d\\omega_D^2/dR|_{R_*}$": (c20["slope_hex_lo"], c20["slope_hex_hi"]),
    }
    for lbl, c_hex in cert_pairs.items():
        hlo, hhi = t2_map[lbl]
        if (hlo, hhi) != c_hex:
            raise AssertionError(f"paper.md Table 2 {lbl} hex mismatch vs C archive: {(hlo, hhi)} != {c_hex}")
        s_lo, s_hi = t1_map[lbl]
        check_outward_pair(f"paper.md Table1 {lbl}", s_lo, s_hi, hex_to_frac(hlo), hex_to_frac(hhi))
        checked += 1

    return checked


def verify_bundle(cert: str, paper: str) -> int:
    # Check both bracket blocks in cert_output.txt
    blocks = re.split(r"=== (?:IEEE-754|20-Digit)", cert)[1:]
    if len(blocks) != 2:
        raise AssertionError(f"Expected 2 bracket blocks in {CERT_PATH}, found {len(blocks)}")

    checked = 0
    cert_data = {}
    for idx, blk in enumerate(blocks):
        tag = "dbl" if idx == 0 else "20d"
        info = {}

        # R_lo and R_hi DD components vs bin64_out
        for rname in ("R_lo", "R_hi"):
            m = re.search(
                rf"{rname} = ([0-9.]+) \(dd=\(([^,]+),\s*([^,]+),\s*r=([^)]+)\),\s*bin64_out=\[([^,]+),\s*([^\]]+)\]\)",
                blk,
            )
            if not m:
                raise AssertionError(f"Missing {rname} line in {tag} block")
            rat_val = dec_to_frac(m.group(1))
            dd_lo, dd_hi = dd_to_frac_bounds(m.group(2), m.group(3), m.group(4))
            b_lo, b_hi = hex_to_frac(m.group(5)), hex_to_frac(m.group(6))
            if not (b_lo <= dd_lo and dd_hi <= b_hi):
                raise AssertionError(f"{tag} {rname}: bin64_out does not enclose DD interval")
            if idx == 1:
                if not (dd_lo <= rat_val <= dd_hi):
                    raise AssertionError(f"{tag} {rname}: DD interval does not enclose rational {m.group(1)}")
            else:
                if rname == "R_lo" and not (dd_hi <= rat_val):
                    raise AssertionError(f"{tag} {rname}: binary64 outer lower bound > decimal {m.group(1)}")
                if rname == "R_hi" and not (rat_val <= dd_lo):
                    raise AssertionError(f"{tag} {rname}: binary64 outer upper bound < decimal {m.group(1)}")
            info[f"{rname}_str"] = m.group(1).strip()
            info[f"{rname}_b_lo_str"] = m.group(5).strip()
            info[f"{rname}_b_hi_str"] = m.group(6).strip()
            checked += 1
        info["R_bin64_lo_str"] = info["R_lo_b_lo_str"]
        info["R_bin64_hi_str"] = info["R_hi_b_hi_str"]

        # width <= dec (hex=...)
        mw = re.search(r"width <= ([0-9.eE+-]+) \(hex=([^,]+),", blk)
        if not mw:
            raise AssertionError(f"Missing width line in {tag} block")
        check_outward_upper(f"{tag} width", mw.group(1), hex_to_frac(mw.group(2)))
        checked += 1

        # min v([0,X_*]) >= dec (hex=...), v(X_*), v'(X_*) at R_lo
        mv = re.search(
            r"R_lo: min v\(\[0,X_\*\]\) >= ([0-9.eE+-]+) \(hex=([^)]+)\),\s*"
            r"v\(X_\*\) in \[([^,]+),\s*([^\]]+)\] \(hex=\[([^,]+),\s*([^\]]+)\]\),\s*"
            r"v'\(X_\*\) in \[([^,]+),\s*([^\]]+)\] \(hex=\[([^,]+),\s*([^\]]+)\]\)",
            blk,
        )
        if not mv:
            raise AssertionError(f"Missing min v (hex) / v / v' line in {tag} block")
        min_v_lo = dec_to_frac(mv.group(1))
        min_v_hex = hex_to_frac(mv.group(2))
        v_lo_hex = (mv.group(5).strip(), mv.group(6).strip())
        vp_lo_hex = (mv.group(9).strip(), mv.group(10).strip())
        if not (Fraction(0) < min_v_lo <= min_v_hex):
            raise AssertionError(
                f"{tag} min v([0,X_*]) inward or non-positive: decimal {mv.group(1)} vs exact hex {mv.group(2)}"
            )
        if not (min_v_hex <= hex_to_frac(v_lo_hex[1])):
            raise AssertionError(f"{tag} min v([0,X_*]) hex {mv.group(2)} > v_lo_hi {v_lo_hex[1]}")
        check_outward_pair(f"{tag} v_lo(X_*)", mv.group(3), mv.group(4), hex_to_frac(v_lo_hex[0]), hex_to_frac(v_lo_hex[1]))
        check_outward_pair(f"{tag} vp_lo(X_*)", mv.group(7), mv.group(8), hex_to_frac(vp_lo_hex[0]), hex_to_frac(vp_lo_hex[1]))
        info["v_lo"] = v_lo_hex
        info["vp_lo"] = vp_lo_hex
        checked += 3

        # tail q_lo(X_*) >= dec (hex=...)
        mt = re.search(r"tail q_lo\(X_\*\) >= ([0-9.eE+-]+) \(hex=([^,]+),", blk)
        if not mt:
            raise AssertionError(f"Missing tail line in {tag} block")
        check_outward_lower(f"{tag} q_tail_lo", mt.group(1), hex_to_frac(mt.group(2)))
        checked += 1

        # R_hi v(X_*)
        mhi = re.search(r"R_hi: v\(X_\*\) in \[([^,]+),\s*([^\]]+)\] \(hex=\[([^,]+),\s*([^\]]+)\]\)", blk)
        if not mhi:
            raise AssertionError(f"Missing R_hi v line in {tag} block")
        v_hi_hex = (mhi.group(3).strip(), mhi.group(4).strip())
        check_outward_pair(f"{tag} v_hi(X_*)", mhi.group(1), mhi.group(2), hex_to_frac(v_hi_hex[0]), hex_to_frac(v_hi_hex[1]))
        info["v_hi"] = v_hi_hex
        checked += 1

        # slope
        ms = re.search(
            r"Hellmann-Feynman slope.*?in \[([^,]+),\s*([^\]]+)\] \(dd=\(([^,]+),\s*([^,]+),\s*r=([^)]+)\),\s*hex=\[([^,]+),\s*([^\]]+)\]",
            blk,
        )
        if not ms:
            raise AssertionError(f"Missing slope line in {tag} block")
        dd_sl_lo, dd_sl_hi = dd_to_frac_bounds(ms.group(3), ms.group(4), ms.group(5))
        b_sl_lo, b_sl_hi = hex_to_frac(ms.group(6)), hex_to_frac(ms.group(7))
        if not (b_sl_lo <= dd_sl_lo and dd_sl_hi <= b_sl_hi):
            raise AssertionError(f"{tag} slope: hex does not enclose DD interval")
        check_outward_pair(f"{tag} slope", ms.group(1), ms.group(2), b_sl_lo, b_sl_hi)
        info["slope_dd_lo"] = dd_sl_lo
        info["slope_dd_hi"] = dd_sl_hi
        info["slope_hex_lo"] = ms.group(6).strip()
        info["slope_hex_hi"] = ms.group(7).strip()
        checked += 1
        cert_data[tag] = info

    checked += verify_paper_text(paper, cert_data)
    return checked


def run_self_test(cert: str, paper: str) -> None:
    base_checked = verify_bundle(cert, paper)
    assert base_checked >= 30, "unsabotaged control must pass"
    pat = re.compile(r"(R_lo: min v\(\[0,X_\*\]\) >= )([0-9.eE+-]+)( \(hex=[^)]+\))")
    matches = list(pat.finditer(cert))
    if len(matches) != 2:
        raise AssertionError(f"Expected 2 min v lines for self-test, found {len(matches)}")

    mutants = [
        ("both_minima_inflated_1e-05_and_8e-11", ["1.0e-05", "8.0e-11"]),
        ("dbl_minimum_inflated_1e-05", ["1.0e-05", matches[1].group(2)]),
        ("20d_minimum_inflated_8e-11", [matches[0].group(2), "8.0e-11"]),
    ]
    rejected = 0
    for label, vals in mutants:
        idx = 0

        def _repl(m):
            nonlocal idx
            out = f"{m.group(1)}{vals[idx]}{m.group(3)}"
            idx += 1
            return out

        mutated_cert = pat.sub(_repl, cert, count=2)
        try:
            verify_bundle(mutated_cert, paper)
        except AssertionError as exc:
            rejected += 1
            print(f"SELF_TEST_MUTANT {label}: REJECTED ({exc})")
        else:
            raise AssertionError(f"SELF_TEST FAILED: mutant {label} was not rejected!")

    assert rejected == len(mutants), "sabotaged mutants must fail"
    print(f"SELF_TEST: PASS ({base_checked} baseline checks + {len(mutants)}/{len(mutants)} mutated-minima rejections)")


def main():
    ap = argparse.ArgumentParser(description="Strict outward-rounding decimal checker")
    ap.add_argument("--self-test", action="store_true", help="run regression tests rejecting mutated minima")
    args = ap.parse_args()

    with open(CERT_PATH, "r", encoding="utf-8") as f:
        cert = f.read()
    if not os.path.isfile(PAPER_PATH):
        raise AssertionError(f"Missing required paper source {PAPER_PATH}")
    with open(PAPER_PATH, "r", encoding="utf-8") as f:
        paper = f.read()

    if args.self_test:
        run_self_test(cert, paper)
        return

    checked = verify_bundle(cert, paper)
    print(f"OUTWARD_DECIMAL_CHECK: PASS (0 inward endpoints across {checked} interval/bound checks)")


if __name__ == "__main__":
    main()
