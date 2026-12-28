# Double Sine-Gordon Half-Harmonic Resonance: Lean 4 Formalization

Standalone Lean `v4.36.0` formalization (zero external dependencies, `0 sorry`, `0 native_decide`, `leanchecker` exit `0`).

## Modules

- `DsgHalfHarmonic/OrderedField.lean`: Standalone `OrderedField` abstraction and constructive exact-rational model `ExactRat.Q`.
- `DsgHalfHarmonic/HyperbolicCalculus.lean`: `HyperbolicField`, relational differentiation `DiffOps.HasDeriv`, and first-order Darboux operators `opA` and `opAStar` with exact algebraic operator identities `A^* A = -d^2 + (W^2 + W')` and `A A^* = -d^2 + (W^2 - W')`.
- `DsgHalfHarmonic/DarbouxPotential.lean`: Exact algebraic equivalence `U_1711 = U_R`, `R = 0` sine-Gordon reduction, derivative of `W_R`, operator factorizations `L_{0,R} = A_R^* A_R` and `L_{1,R} = A_R A_R^* = -d_x^2 + 1 + Q_{1,R}`, and zero mode `phi_R' in ker(A_R)` (pointwise formulas with supplied derivatives, without constructing Sobolev operators).
- `DsgHalfHarmonic/ComparisonAndMonotonicity.lean`: Pointwise comparison `-2 sech^2(x) < Q_{1,R}(x) < 0`, Pöschl-Teller comparison (`at_most_one_bound_state_below_one` with explicit span-restricted 2-plane witness and `Admissible` potentials), exact global derivative `dQ_{1,R}/dR = -4 sinh(R) cosh(R) / (S + cosh^2(x))^2 < 0`, global strict monotonicity `omega_D_sq_strictAnti`, and `at_most_one_crossing`.
- `DsgHalfHarmonic/RiccatiTailAndEnclosure.lean`: Separated `CalculusBridge` (IVT + MVT) and `SpectralBoundaryBridge` (binding both Green implications to the normalized even IVP shot `IsHalfHarmonicShot` and carrying the tail derivative `0 < v'`), `riccati_tail_stays_positive`, conditional global enclosure `dsg_global_half_harmonic_uniqueness_and_enclosure`, explicit counterexample rejections (`const_neg_one_not_shot`, `const_one_zero_not_shot`), zero-energy algebraic model checks (`HyperbolicField` + `SpectralModel`, without `DiffOps`) over `ExactRat.Q` (`ConsistencyWitness.hyperbolic_spectral_model_nonempty`, `Q_toySpectralModel_omega2_ne_zero`) and `Q(sqrt 2)` (`hyperbolic_spectral_model_QSqrt2_nonempty`, `QSqrt2_omega2_zero_witness` with `omega2 = 0`, while full `R`-valued Sobolev `H^2(R)` `DiffOps` and `omega2 = 1/4` realization remain analytic prose).
- `DsgHalfHarmonic/RationalWitness.lean`: Exact rational comparisons of supplied decimal bounds `[R_lo_20d, R_hi_20d]` (width `1e-20 < 1e-12`), `[R_lo_dbl, R_hi_dbl]`, Hellmann-Feynman slope window `[-0.4167, -0.4165]`, and concrete Pythagorean rational witnesses (without importing C outputs or proving spectral derivatives).
- `AxiomsCheck.lean`: Prints axiom dependencies for 42 audited theorem declarations (`propext`, `Classical.choice`, `Quot.sound` only).

## Verification

```bash
lake build
lake env leanchecker DsgHalfHarmonic
lake env lean AxiomsCheck.lean
```
