#!/usr/bin/env python3
"""
Standalone zero-dependency replay harness for the strict-C99 interval certifier
(`code/cert_dsg_half_harmonic.c`) of the Double Sine-Gordon global half-harmonic
threshold (R_* = 1.62274305836286673202...).

Compiles `-O0`, `-O2`, and `-O1 -fsanitize=undefined,address`, checks 0 FMA /
0 hwsqrt / 0 x87 / 0 libm, verifies 3-way byte-identical parity, and writes the
certified output, and asserts 3-way parity and 6/6 paired control+sabotage rejections.
"""
import argparse
import hashlib
import os
import re
import resource
import subprocess
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
SRC_C = os.path.join(SCRIPT_DIR, "cert_dsg_half_harmonic.c")
BUILD_DIR = os.path.join(SCRIPT_DIR, "build_verify")

CFLAGS_BASE = [
    "-std=c99",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-ffp-contract=off",
    "-frounding-math",
    "-fno-math-errno",
    "-fno-trapping-math",
    "-mno-fma",
    "-mno-80387",
    "-fno-builtin",
]


def _audit_binary(bin_path, label):
    dis = subprocess.run(
        ["objdump", "-d", "--no-show-raw-insn", bin_path],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    mnems = []
    for line in dis.splitlines():
        parts = line.split("\t")
        if len(parts) >= 2:
            tok = parts[1].strip().split()
            if tok:
                mnems.append(tok[0])
    fma = sum(1 for m in mnems if re.match(r"^(vf(n?m)(add|sub))", m))
    hwsqrt = sum(1 for m in mnems if re.match(r"^(v?sqrt[sp][sd]|fsqrt)$", m))
    x87 = sum(
        1
        for m in mnems
        if re.match(
            r"^(f(ld|st|add|sub|mul|div|ild|ist)[a-z0-9]*|fsin|fcos|fsincos|fptan|fpatan|fyl2x|fyl2xp1|f2xm1)$",
            m,
        )
    )
    elf = subprocess.run(["readelf", "-d", bin_path], capture_output=True, text=True, check=True).stdout
    libm = sum(1 for ln in elf.splitlines() if "libm" in ln)
    if fma or hwsqrt or x87 or libm:
        raise SystemExit(f"{label} binary audit failed: FMA={fma} hwsqrt={hwsqrt} x87={x87} libm={libm}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None, help="output file path (default stdout)")
    args = ap.parse_args()

    os.makedirs(BUILD_DIR, exist_ok=True)
    soft_as, _ = resource.getrlimit(resource.RLIMIT_AS)
    san_flags = (
        ["-O1", "-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
        if soft_as == resource.RLIM_INFINITY
        else ["-O1", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
    )
    specs = [
        ("O0", ["-O0"]),
        ("O2", ["-O2"]),
        ("ubsan", san_flags),
    ]
    outputs = {}
    for tag, opt_flags in specs:
        bin_path = os.path.join(BUILD_DIR, f"cert_{tag}")
        subprocess.run(["gcc"] + CFLAGS_BASE + opt_flags + ["-o", bin_path, SRC_C], check=True)
        _audit_binary(bin_path, f"cert_{tag}")
        res = subprocess.run([bin_path], capture_output=True, text=True)
        if res.returncode != 0:
            raise SystemExit(f"cert_{tag} exited {res.returncode}:\n{res.stdout}\n{res.stderr}")
        outputs[tag] = res.stdout

    if not (outputs["O0"] == outputs["O2"] == outputs["ubsan"]):
        raise SystemExit("3-way parity mismatch between -O0, -O2, and UBSan")

    text = outputs["O2"]
    if not text.strip().endswith("ALL CERTIFICATIONS PASSED"):
        raise SystemExit("cert_O2 did not end with ALL CERTIFICATIONS PASSED")
    ctrl_pass = len(re.findall(r"^  Test [1-6] \(.*\): +CTRL=PASS ", text, re.M))
    sab_ok = len(re.findall(r"^  Test [1-6] \(.*\): +CTRL=PASS SAB=REJECTED mask=[01]{7} \(OK\)$", text, re.M))
    sab_accepted = re.search(r"SAB=(?:PASS|ACCEPTED)", text) is not None
    assert ctrl_pass == 6, "unsabotaged positive control must pass"
    assert not sab_accepted and sab_ok == 6, "sabotaged mutants must fail cleanly (6/6)"
    if ctrl_pass != 6 or sab_accepted or sab_ok != 6:
        raise SystemExit(f"Expected 6/6 targeted sabotage rejections, got ctrl={ctrl_pass} sab={sab_ok}")

    sha = hashlib.sha256(text.encode("utf-8")).hexdigest()
    sys.stderr.write(f"PARITY_OK: -O0 == -O2 == UBSan (SHA-256 {sha})\n")
    if args.out:
        os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
