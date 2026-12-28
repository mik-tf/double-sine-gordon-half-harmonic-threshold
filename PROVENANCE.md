# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Timeline

| Date (UTC) | Milestone |
|---|---|
| 2026-12-28 | Analytic Darboux factorization design and 60-digit working-precision `mpmath` verification of `L_{1,R} = -d_x^2 + 1 + Q_{1,R}(x)`, global strict monotonicity `d(omega_D^2)/dR < 0` on `(0, infinity)`, and crossing `R_* = 1.622743058362866732022...`. |
| 2026-12-28 | Independent cross-family adversarial priority audit by `ChatGPT (OpenAI)` inspecting proof bodies and intermediate estimates of Campbell-Peyrard-Sodano (1986), Sodano-El-Batanouny-Willis (1986), Gani et al. (`arXiv:1711.01918`), Campos-Mohammadi (`arXiv:2103.04908`), Chen-Li-Yang (`arXiv:2611.13279`), and Zenodo deposits (`PARTIAL_OVERLAP`, clear for exact global spectral count, global monotonicity/uniqueness on `(0, infinity)`, 20-digit zero-`libm` enclosure, and standalone `0 sorry` Lean 4 formalization), supplemented by a six-source `lit-check` scan across arXiv, Crossref, Zenodo, GitHub, Hexagon, and OpenAlex. |
| 2026-12-28 | Certified computational and formal package: standalone zero-`libm` 106-bit C99 directed-rounding certifier (`code/cert_dsg_half_harmonic.c`, `0 FMA / 0 hwsqrt / 0 x87 / 0 libm`, byte-identical `-O0 == -O2 == UBSan`, `6/6` targeted sabotage rejections, `0` inward decimal endpoints), 60-digit working-precision `mpmath` cross-check (`code/check_mpmath.py`), and standalone `0 sorry` Lean 4.36.0 formalization (`lean/`, `42` audited theorem declarations, `lake env leanchecker DsgHalfHarmonic` exit `0`). |
| 2026-12-28 | Manuscript (`paper.md`), companion plain-English introduction (`intro/intro.md`), two Okabe-Ito publication figures (`figures/make_figures.py`), compiled PDFs, lossless `%a` hex + DD component logging, `Makefile`, and release metadata. |

## Priority Audit

An independent cross-family adversarial priority audit by `ChatGPT (OpenAI)` on 2026-12-28 checked primary texts, proof bodies, and intermediate estimates across Campbell-Peyrard-Sodano (1986), Sodano-El-Batanouny-Willis (1986), Gani et al. (`arXiv:1711.01918`), Campos-Mohammadi (`arXiv:2103.04908`, physical observation of `omega_D = 1/2`), and Chen-Li-Yang (`arXiv:2611.13279`, Sec. 10, Prop. 10.1: perturbative small-`eta` expansion `1 - (256/9) eta^2 + O(eta^3)` and exact Darboux partner formula). Based on the literature located in that audit and our six-source literature search, no prior rigorous interval enclosure of `R_*`, global strict monotonicity and uniqueness proof on `(0, infinity)`, or Lean 4 formalization was found, while prior work is credited explicitly in `paper.md` and `intro/intro.md`.

## Authorship

- Named author: Michaël Perreault, ORCID `0009-0003-0017-7658`, Independent researcher.
- AI assistance: disclosed in `Use of AI` using canonical product-family names (`Gemini (Google)`, `ChatGPT (OpenAI)`, `Qwen (Alibaba)`, and `Grok (xAI)`).

## Formalized Scope (Lean 4 and C99)

Within the layered verification boundary, Lean 4.36.0 (`lean/`, `42` selected declarations audited in `lean/AxiomsCheck.lean` and all public declarations across the six modules checked with `0 sorry`, `0 native_decide`, `lake env leanchecker DsgHalfHarmonic` exit `0`, standard kernel axioms only) formalizes:
- the `OrderedField` abstraction with constructive `ExactRat.Q` model, and `HyperbolicCalculus` assuming hyperbolic and differential laws;
- pointwise formulas in `DarbouxPotential` with supplied derivatives (`U_1711 = U_R`, `U_R_zero`, `Q_1_zero`, `W_R_sq_add_deriv`, `W_R_sq_sub_deriv`, `W_R_hasDeriv`, `darboux_factorization_L0`, `darboux_factorization_L1`, and the algebraic zero mode `phi_R' in ker(A_R)` without constructing Sobolev operators);
- `ComparisonAndMonotonicity` (`-2 sech^2(x) < Q_{1,R}(x) < 0`, `dQ_{1,R}/dR < 0`, span-restricted 2-plane comparison `at_most_one_bound_state_below_one` for admissible potentials, strict Rayleigh comparison `omega_D_sq_strictAnti`, and `at_most_one_crossing` given ground-state existence, the variational principle, and Pöschl-Teller orthogonal positivity);
- `RiccatiTailAndEnclosure` (`riccati_tail_stays_positive` from `CalculusBridge`, `dsg_global_half_harmonic_uniqueness_and_enclosure` conditionally on `SpectralBoundaryBridge` with normalized even IVP shots `IsHalfHarmonicShot` at both endpoints and tail derivative `0 < v'`, explicit counterexample rejections `const_neg_one_not_shot` / `const_one_zero_not_shot`, and zero-energy algebraic model checks over `ExactRat.Q` and `Q(sqrt 2)` inhabiting `(HyperbolicField, SpectralModel)` without `DiffOps`: `ConsistencyWitness.hyperbolic_spectral_model_nonempty` with `Q_toySpectralModel_omega2_ne_zero`, plus `hyperbolic_spectral_model_QSqrt2_nonempty` and zero-energy witness `QSqrt2_omega2_zero_witness` with `omega2 = 0`; the full `R`-valued Sobolev `H^2(R)` `DiffOps` and `omega2 = 1/4` realization remain analytic prose);
- `RationalWitness` comparing supplied decimal rationals (`R_20d`, `R_dbl`, `slope_cert`) and testing the slope window (neither importing C outputs nor proving that a spectral derivative lies in that window).

The standalone zero-`libm` C99 certifier (`code/cert_dsg_half_harmonic.c`) certifies all finite-interval degree-26 Taylor ODE propagation, sign changes, and Hellmann-Feynman integral bounds.

## Unformalized-Prose Lemma Inventory

The following real-analytic continuum bridges are proved in prose in `paper.md` (Propositions 3 through 7) and are not formalized in Lean 4 or C99:

| Lemma / Result | Exact Proof Location in `paper.md` | Status (new deduction vs cited ingredient) | Why not in Lean/C99 | Independent referee status |
|---|---|---|---|---|
| Isospectrality of `L_{0,R}` and `L_{1,R}` on `(0, 1)` with parity flip and essential spectrum `[1, infinity)` | Proposition 3 (`#sec.factorization`) | new deduction (using standard `H^2(R)` regularity, `W_R in W^{1,infinity}`, and Weyl essential-spectrum invariance) | Sobolev-space operator domain and essential spectrum theory outside standalone Lean kernel | Audited in Round 1 by `ChatGPT (OpenAI)` (`PASS`) |
| Pöschl-Teller orthogonal positivity `⟨f, H_{PT} f⟩ >= 0` for `f perp sech` and plateau trial-function existence of `omega_D^2(R) < 1` | Proposition 4 (`#sec.count`) | new deduction (uses Pöschl-Teller factorization [PT33] and Courant-Fischer min-max [RS78]) | `H^1(R)` integral forms and plateau cutoff construction outside standalone Lean kernel | Audited in Round 1 by `ChatGPT (OpenAI)` (`PASS`) |
| `C^infty` Hellmann-Feynman differentiability of `omega_D^2(R)` and asymptotic limits `lim_{R->0^+} omega_D^2 = 1`, `lim_{R->infty} omega_D^2 = 0` | Proposition 5 (`#sec.global-mono`) | new deduction (uses cited Feynman-Hellmann perturbation theorem [Fey39] and min-max comparison) | Analytic perturbation theory in `L^2(R)` outside standalone Lean kernel | Audited in Round 1 by `ChatGPT (OpenAI)` (`PASS`) |
| Green's identity bracketing on `[0, L]` (`omega_D^2(R_lo) > 1/4`) and `[0, z]` (`omega_D^2(R_hi) < 1/4`), plus exponential tail maximum-principle bounds on `[12, infinity)` for the Hellmann-Feynman integrals | Propositions 6 and 7 (`#sec.riccati`, `#sec.slope`) | new deduction (uses 1D Sturm-Liouville Green's identity and linear maximum principle) | Improper integrals and `H^2(R)` eigenfunction asymptotics outside standalone Lean kernel | Audited in Round 1 by `ChatGPT (OpenAI)`; revised for Round 2 re-check by `ChatGPT (OpenAI)` |
