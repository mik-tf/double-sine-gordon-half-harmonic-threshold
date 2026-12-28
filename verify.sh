#!/usr/bin/env bash
# Self-contained verification suite for double-sine-gordon-half-harmonic-threshold:
#   ./verify.sh           -> run sha256 (if present), c99, outward_dec, mpmath, lean, text hygiene
#   ./verify.sh c99       -> compile -O0, -O2, UBSan; check binary audit + parity + sabotage
#   ./verify.sh mpmath    -> 60-digit working precision independent mpmath cross-check
#   ./verify.sh lean      -> lake build + leanchecker + AxiomsCheck (if lake present)
#   ./verify.sh sha256    -> verify results/SHA256SUMS
set -euo pipefail

PKG_DIR="$(cd "$(dirname "$0")" && pwd)"
CODE_DIR="$PKG_DIR/code"
LEAN_DIR="$PKG_DIR/lean"
RES_DIR="$PKG_DIR/results"
OUT_DIR="$CODE_DIR/build_verify"
MODE="${1:-all}"

CC="${CC:-gcc}"
PYTHON="${PYTHON:-python3}"
CFLAGS="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -frounding-math -fno-math-errno -fno-trapping-math -mno-fma -mno-80387 -fno-builtin"

grep_must_not_match() {
  local msg="$1"; shift
  local rc=0
  grep "$@" && rc=0 || rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "ERROR: $msg" >&2
    return 1
  elif [ "$rc" -ne 1 ]; then
    echo "ERROR: grep failed with status $rc while checking: $msg" >&2
    return 1
  fi
}

audit_bin() {
  local b="$1" label="$2"
  local dis_f="$OUT_DIR/${label}.dis"
  local elf_f="$OUT_DIR/${label}.elf"
  local nm_f="$OUT_DIR/${label}.nm"
  local f q x libm m=0

  objdump -d --no-show-raw-insn "$b" > "$dis_f"
  readelf -d "$b" > "$elf_f"
  nm -u "$b" > "$nm_f"

  f=$(awk -F'\t' 'NF>=2 {print $2}' "$dis_f" | awk '/^(vf(n?m)(add|sub))/ {c++} END{print c+0}')
  q=$(awk -F'\t' 'NF>=2 {print $2}' "$dis_f" | awk '/^(v?sqrt[sp][sd]|fsqrt)(\s|$)/ {c++} END{print c+0}')
  x=$(awk -F'\t' 'NF>=2 {print $2}' "$dis_f" | awk '/^(f(ld|st|add|sub|mul|div|ild|ist)[a-z0-9]*|fsin|fcos|fsincos|fptan|fpatan|fyl2x|fyl2xp1|f2xm1)(\s|$)/ {c++} END{print c+0}')
  libm=$(awk '/libm/ {c++} END{print c+0}' "$elf_f")
  bad_sym=$(awk '{print $NF}' "$nm_f" | sed 's/@.*//' | awk '!/^(__|_|(printf|fprintf|sprintf|snprintf|puts|putchar|fwrite|fflush|strcmp|strncmp|strlen|atoi|strtol|exit|abort|malloc|free|calloc|realloc|memcpy|memset|memmove)$)/ {print}')
  if [ -n "$bad_sym" ]; then
    m=$(printf '%s\n' "$bad_sym" | wc -l)
    echo "${label}: unexpected external symbols: $bad_sym" >&2
  fi
  echo "${label}: FMA=$f hwsqrt=$q x87=$x libm_needed=$libm bad_math_sym=$m"
  [ "$f$q$x$libm$m" = "00000" ]
}

run_c99() {
  mkdir -p "$OUT_DIR"
  $CC $CFLAGS -O0 -o "$OUT_DIR/cert_O0" "$CODE_DIR/cert_dsg_half_harmonic.c"
  $CC $CFLAGS -O2 -o "$OUT_DIR/cert_O2" "$CODE_DIR/cert_dsg_half_harmonic.c"
  $CC $CFLAGS -O1 -fsanitize=undefined,address -fno-sanitize-recover=all -o "$OUT_DIR/cert_ubsan" "$CODE_DIR/cert_dsg_half_harmonic.c"

  audit_bin "$OUT_DIR/cert_O0" "cert_O0"
  audit_bin "$OUT_DIR/cert_O2" "cert_O2"
  audit_bin "$OUT_DIR/cert_ubsan" "cert_ubsan"

  "$OUT_DIR/cert_O0" > "$OUT_DIR/cert_O0.txt"
  "$OUT_DIR/cert_O2" > "$OUT_DIR/cert_O2.txt"
  "$OUT_DIR/cert_ubsan" > "$OUT_DIR/cert_ubsan.txt"

  cmp "$OUT_DIR/cert_O0.txt" "$OUT_DIR/cert_O2.txt"
  cmp "$OUT_DIR/cert_O2.txt" "$OUT_DIR/cert_ubsan.txt"
  echo "PARITY: BYTE_IDENTICAL (-O0 == -O2 == UBSan)"

  if ! tail -n 1 "$OUT_DIR/cert_O2.txt" | grep -qx 'ALL CERTIFICATIONS PASSED'; then
    echo "ERROR: cert_O2 did not finish with ALL CERTIFICATIONS PASSED" >&2
    return 1
  fi
  local ctrl_ok sab_ok
  ctrl_ok=$(awk '/^  Test [1-6] \(.*\): +CTRL=PASS / {c++} END{print c+0}' "$OUT_DIR/cert_O2.txt")
  sab_ok=$(awk '/^  Test [1-6] \(.*\): +CTRL=PASS SAB=REJECTED mask=[01]{7} \(OK\)$/ {c++} END{print c+0}' "$OUT_DIR/cert_O2.txt")
  [ "$ctrl_ok" -eq 6 ] || { echo "ERROR: unsabotaged positive control failed ($ctrl_ok/6)" >&2; return 1; }
  if grep -qE 'SAB=(PASS|ACCEPTED)' "$OUT_DIR/cert_O2.txt" || [ "$sab_ok" -ne 6 ]; then
    echo "ERROR: sabotaged mutant failed to reject ($sab_ok/6)" >&2
    return 1
  fi
  echo "SABOTAGE: 6/6 targeted paired control+sabotage tests passed"

  if [ -f "$RES_DIR/cert_output.txt" ]; then
    cmp "$OUT_DIR/cert_O2.txt" "$RES_DIR/cert_output.txt"
    echo "ARCHIVE: matches results/cert_output.txt"
    $PYTHON -B "$CODE_DIR/check_outward_decimals.py"
    $PYTHON -B "$CODE_DIR/check_outward_decimals.py" --self-test
  fi
}

run_mpmath() {
  mkdir -p "$OUT_DIR"
  $PYTHON -B "$CODE_DIR/check_mpmath.py" > "$OUT_DIR/mpmath_crosscheck.txt"
  if ! tail -n 1 "$OUT_DIR/mpmath_crosscheck.txt" | grep -qx 'ALL MPMATH CROSS-CHECKS PASSED'; then
    echo "ERROR: mpmath cross-check did not finish with ALL MPMATH CROSS-CHECKS PASSED" >&2
    return 1
  fi
  if [ -f "$RES_DIR/mpmath_crosscheck.txt" ]; then
    cmp "$OUT_DIR/mpmath_crosscheck.txt" "$RES_DIR/mpmath_crosscheck.txt"
    echo "ARCHIVE: matches results/mpmath_crosscheck.txt"
  fi
}

run_lean() {
  mkdir -p "$OUT_DIR"
  grep_must_not_match "sorry or native_decide found in Lean sources" \
    -rnE '^[[:space:]]*[^-].*\b(sorry|native_decide)\b|^\s*(sorry|native_decide)\b' \
    "$LEAN_DIR/DsgHalfHarmonic" "$LEAN_DIR/DsgHalfHarmonic.lean" "$LEAN_DIR/AxiomsCheck.lean"
  if [ "${SKIP_LEAN:-0}" = "1" ]; then
    echo "LEAN: skipped via SKIP_LEAN=1 (source hygiene verified)"
    return 0
  fi
  (
    cd "$LEAN_DIR"
    lake build
    lake env leanchecker DsgHalfHarmonic
    lake env lean AxiomsCheck.lean > "$OUT_DIR/axioms_check.txt"
  )
  grep_must_not_match "sorryAx or Lean.ofReduceBool found in axioms_check.txt" \
    -qE 'sorryAx|Lean\.ofReduceBool' "$OUT_DIR/axioms_check.txt"
  local ax_cnt
  ax_cnt=$($PYTHON -B - "$OUT_DIR/axioms_check.txt" "$LEAN_DIR/AxiomsCheck.lean" <<'PY'
import re, sys

ax_text = open(sys.argv[1], "r", encoding="utf-8").read()
src_text = open(sys.argv[2], "r", encoding="utf-8").read()
expected = re.findall(r"^#print axioms (DsgHalfHarmonic\.[A-Za-z0-9_.']+)", src_text, re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}

blocks = re.findall(
    r"^'(DsgHalfHarmonic\.[^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
    ax_text,
    re.M | re.DOTALL,
)
if len(blocks) != len(expected) or len(blocks) != 42:
    raise SystemExit(f"ERROR: expected 42 axiom reports ({len(expected)} in AxiomsCheck.lean), got {len(blocks)}")

seen = []
for name, clause, ax_list in blocks:
    seen.append(name)
    if ax_list:
        axioms = {x.strip() for x in ax_list.split(",") if x.strip()}
        bad = axioms - allowed
        if bad:
            raise SystemExit(f"ERROR: disallowed axioms on {name}: {sorted(bad)}")

if seen != expected:
    raise SystemExit("ERROR: axiom report declarations do not match AxiomsCheck.lean")
print(len(blocks))
PY
)
  if [ ! -f "$RES_DIR/axioms_check.txt" ]; then
    echo "ERROR: missing results/axioms_check.txt archive" >&2
    return 1
  fi
  cmp "$OUT_DIR/axioms_check.txt" "$RES_DIR/axioms_check.txt"
  echo "LEAN: lake build + leanchecker + AxiomsCheck ($ax_cnt/42 audited declarations, whitelist OK, archive match) PASSED"
}

run_hygiene() {
  grep_must_not_match "em/en dash found in package files" \
    -rnIP '[\x{2013}\x{2014}]' "$PKG_DIR" --exclude-dir=build_verify --exclude-dir=.lake
  if ! command -v pdftotext >/dev/null 2>&1; then
    echo "ERROR: pdftotext is required for PDF hygiene verification" >&2
    return 1
  fi
  local pdf pdf_txt txt_rc
  for pdf in "$PKG_DIR/double-sine-gordon-half-harmonic-threshold.pdf" "$PKG_DIR/intro/intro.pdf"; do
    if [ ! -f "$pdf" ]; then
      echo "ERROR: missing expected PDF for hygiene verification: $pdf" >&2
      return 1
    fi
    if ! pdf_txt="$(pdftotext "$pdf" -)"; then
      echo "ERROR: pdftotext failed on $pdf" >&2
      return 1
    fi
    txt_rc=0
    printf '%s' "$pdf_txt" | grep -qP '[\x{2013}\x{2014}]' && txt_rc=0 || txt_rc=$?
    if [ "$txt_rc" -eq 0 ]; then
      echo "ERROR: em/en dash found in extracted text of $pdf" >&2
      return 1
    elif [ "$txt_rc" -ne 1 ]; then
      echo "ERROR: grep failed with status $txt_rc checking $pdf" >&2
      return 1
    fi
  done
  echo "HYGIENE: zero em/en dashes"
}

run_sha256() {
  if [ -f "$RES_DIR/SHA256SUMS" ]; then
    (cd "$PKG_DIR" && sha256sum -c results/SHA256SUMS)
  else
    echo "WARN: results/SHA256SUMS not present yet"
  fi
}

case "$MODE" in
  c99)     run_c99 ;;
  mpmath)  run_mpmath ;;
  lean)    run_lean ;;
  sha256)  run_sha256 ;;
  hygiene) run_hygiene ;;
  all)
    run_hygiene
    run_sha256
    run_c99
    run_mpmath
    run_lean
    echo "ALL PHASE 1 VERIFICATION GATES PASSED"
    ;;
  *)
    echo "Usage: $0 [all|c99|mpmath|lean|sha256|hygiene]" >&2
    exit 1
    ;;
esac
