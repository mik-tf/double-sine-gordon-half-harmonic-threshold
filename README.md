# Certified Global Spectral Count, Monotonicity, and Half-Harmonic Resonance Threshold of the Double Sine-Gordon Kink

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-28. (DOI: [10.5281/zenodo.25729832](https://doi.org/10.5281/zenodo.25729832))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25729832.svg)](https://doi.org/10.5281/zenodo.25729832)

We prove global discrete eigenvalue count, global strict monotonicity `d(omega_D^2)/dR < 0` across all `R in (0, infinity)`, global uniqueness, and a certified 20-digit enclosure of the half-harmonic threshold `omega_D^2(R_*) = 1/4` (`omega_D(R_*) = 1/2`) for the one-dimensional double sine-Gordon kink fluctuation operator `L_{0,R} = -d_x^2 + U_R(x)`. Using the global Darboux factorization `L_{0,R} = A_R^* A_R` and supersymmetric partner `L_{1,R} = A_R A_R^* = -d_x^2 + 1 + Q_{1,R}(x)` with `Q_{1,R}(x) = -2 S / (cosh^2(x)(S + cosh^2(x)))` (`S = sinh^2 R`), pointwise comparison `-2 sech^2(x) < Q_{1,R}(x) < 0` proves that `L_{1,R}` has exactly one bound state `omega_D^2(R) in (0, 1)` for every `R > 0`, while `d Q_{1,R}/dR < 0` everywhere proves `d(omega_D^2)/dR < 0` on `(0, infinity)`. Combining Sturm bracketing, Riccati tail non-oscillation on `[X_*, infinity)`, a standalone zero-`libm` 106-bit C99 directed-rounding certifier, 60-digit working-precision `mpmath` cross-checks, and a standalone zero-`sorry` Lean 4.36.0 formalization certifies:

- **Certified 20-digit rational bracket:** `R_* in [1.62274305836286673202, 1.62274305836286673203]` (exact rational width `1e-20 < 1e-12`).
- **Certified decimal and IEEE-754 binary64 outer brackets:** exact decimal `[1.62274305836280, 1.62274305836295]` (width `1.5e-13`), enclosed in IEEE-754 binary64 `[0x1.9f6c16cd7aafdp+0, 0x1.9f6c16cd7ada1p+0]` (width `<= 1.5011e-13 < 1e-12`).
- **Certified Hellmann-Feynman slope:** `d(omega_D^2)/dR |_{R_*} in [-0.416615974816, -0.416615974812]` (inside `[-0.4167, -0.4165] < 0`).

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `double-sine-gordon-half-harmonic-threshold.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | a plain-language introduction for non-specialists |
| `code/` | standalone zero-`libm` 106-bit C99 directed-rounding certifier (`cert_dsg_half_harmonic.c`), outward-decimal verifier (`check_outward_decimals.py`), C99 parity harness (`replay_c99.py`), and 60-digit working-precision `mpmath` cross-check (`check_mpmath.py`) |
| `lean/` | standalone Lean 4.36.0 formalization (`OrderedField`, `HyperbolicCalculus`, `DarbouxPotential`, `ComparisonAndMonotonicity`, `RiccatiTailAndEnclosure`, `RationalWitness`, `AxiomsCheck` covering 42 audited theorem declarations; algebraic/spectral identities, zero-energy algebraic model checks without Sobolev `DiffOps`, and rational bounds; continuum `H^2(R)`/`omega2 = 1/4` realization in prose) |
| `figures/` | two Okabe-Ito publication figures (PDF and PNG) and `make_figures.py` |
| `results/` | archived `%a` hex + DD component and outward-decimal certificates (`cert_output.txt`), C99 parity/binary/sabotage logs (`c99_verify.txt`), `mpmath` log (`mpmath_crosscheck.txt`), Lean verification logs (`lean_verify.txt`, `axioms_check.txt`), and `SHA256SUMS` |
| `PROVENANCE.md` | provenance, priority audit summary, and unformalized-prose lemma inventory |
| `verify.sh`, `Makefile` | end-to-end verification replay |

## Verification

```text
./verify.sh         # run sha256, C99 -O0/-O2/UBSan parity + 6/6 sabotage + outward decimal check, mpmath, Lean 4
make all            # build, binary audit, 3-way parity, sabotage, mpmath, Lean 4
make figures        # regenerate figures/fig1_darboux_potential_and_spectrum.pdf and figures/fig2_sturm_bracket.pdf
make check-sums     # verify SHA-256 digests in results/SHA256SUMS
```

## Cite as

Michaël Perreault, *Certified Global Spectral Count, Monotonicity, and Half-Harmonic Resonance Threshold of the Double Sine-Gordon Kink*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The manuscripts, archived certificates, and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The C99 code, Python scripts, and Lean 4 formalization are licensed under the MIT License (`LICENSE`).
