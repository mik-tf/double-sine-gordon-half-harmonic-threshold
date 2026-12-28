import DsgHalfHarmonic.DarbouxPotential

/-!
# DsgHalfHarmonic.ComparisonAndMonotonicity

Pointwise bounds, Pöschl-Teller spectral comparison (at most one bound state in
`(0, 1)`), global `R`-derivative `d Q_{1,R}/dR < 0`, global strict monotonicity
`d(omega_D^2)/dR < 0` on `(0, infty)`, and global uniqueness of `R_*`.
-/

namespace DsgHalfHarmonic

section PointwiseBounds

variable {R : Type} [HyperbolicField R]

/-- Pointwise upper bound: `Q_{1,R}(x) < 0` for all `R > 0` and all `x`. -/
theorem Q_1_lt_zero {r : R} (hr : 0 < r) (x : R) : Q_1 r x < 0 := by
  unfold Q_1
  have hnum : -(two * S r) < 0 := neg_neg_of_pos (mul_pos two_pos (S_pos hr))
  have hden : 0 < C x * (S r + C x) := mul_pos (C_pos x) (S_plus_C_pos r x)
  exact div_neg_of_neg_of_pos hnum hden

/-- Pointwise lower bound: `-2 * sech^2(x) < Q_{1,R}(x)` for all `R > 0` and all `x`. -/
theorem neg_two_sech2_lt_Q_1 {r : R} (hr : 0 < r) (x : R) :
    -(two * sech2 x) < Q_1 r x := by
  unfold Q_1 sech2
  have hc : 0 < C x := C_pos x
  have hc_ne : C x ≠ 0 := C_ne_zero x
  have hsc : 0 < S r + C x := S_plus_C_pos r x
  have hsc_ne : S r + C x ≠ 0 := S_plus_C_ne_zero r x
  have hs : 0 < S r := S_pos hr
  have hlt : S r < S r + C x := by
    have h0 : S r + 0 < S r + C x := add_lt_add_left hc (S r)
    rwa [add_zero] at h0
  have hdiv : (two * S r) / (C x * (S r + C x)) < (two * (S r + C x)) / (C x * (S r + C x)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt two_pos)
    exact inv_pos (mul_pos hc hsc)
  have hrhs : (two * (S r + C x)) / (C x * (S r + C x)) = two * (1 / C x) := by
    rw [← div_expand_right hc_ne hsc_ne, mul_div_assoc', mul_one]
  rw [hrhs] at hdiv
  have hneg := neg_lt_neg hdiv
  have eL : -((two * S r) / (C x * (S r + C x))) = -(two * S r) / (C x * (S r + C x)) := neg_div _ _
  have eR : -(two * (1 / C x)) = -(two * (1 / (ch x * ch x))) := rfl
  rwa [eL, eR] at hneg

/-- Combined strict pointwise sandwich: `-2 sech^2(x) < Q_{1,R}(x) < 0` for all `R > 0, x`. -/
theorem Q_1_sandwich {r : R} (hr : 0 < r) (x : R) :
    -(two * sech2 x) < Q_1 r x ∧ Q_1 r x < 0 :=
  ⟨neg_two_sech2_lt_Q_1 hr x, Q_1_lt_zero hr x⟩

/-- Direct algebraic strict anti-monotonicity in `R > 0`:
    if `0 < r1 < r2`, then `Q_{1,r2}(x) < Q_{1,r1}(x)` for all `x`. -/
theorem Q_1_strictAnti_direct {r1 r2 : R} (hr1 : 0 < r1) (h12 : r1 < r2) (x : R) :
    Q_1 r2 x < Q_1 r1 x := by
  have hsh1 : 0 < sh r1 := HyperbolicField.sh_pos r1 hr1
  have hsh_lt : sh r1 < sh r2 := HyperbolicField.sh_strictMono r1 r2 h12
  have hsh2 : 0 < sh r2 := lt_trans hsh1 hsh_lt
  have hS_lt : S r1 < S r2 := by
    unfold S
    have h1 : sh r1 * sh r1 < sh r1 * sh r2 := mul_lt_mul_of_pos_left hsh_lt hsh1
    have h2 : sh r1 * sh r2 < sh r2 * sh r2 := mul_lt_mul_of_pos_right hsh_lt hsh2
    exact lt_trans h1 h2
  have hc : 0 < C x := C_pos x
  have hc_ne : C x ≠ 0 := C_ne_zero x
  have hsc1 : 0 < S r1 + C x := S_plus_C_pos r1 x
  have hsc2 : 0 < S r2 + C x := S_plus_C_pos r2 x
  have hsc1_ne : S r1 + C x ≠ 0 := S_plus_C_ne_zero r1 x
  have hsc2_ne : S r2 + C x ≠ 0 := S_plus_C_ne_zero r2 x
  -- Observe: -Q_1 r x = (two / C x) * (1 - C x / (S r + C x))
  have hdecomp : ∀ r : R, -(Q_1 r x) = (two / C x) * (1 - C x / (S r + C x)) := by
    intro r
    unfold Q_1
    have hsc := S_plus_C_pos r x
    have hsc_ne := S_plus_C_ne_zero r x
    rw [← neg_div, neg_neg]
    have h1 : 1 - C x / (S r + C x) = S r / (S r + C x) := by
      rw [← div_self hsc_ne, div_sub_div_same]
      congr 1
      calc (S r + C x) - C x = S r + (C x + -C x) := by rw [sub_eq_add_neg, OrderedField.add_assoc]
        _ = S r + 0 := by rw [add_right_neg]
        _ = S r := add_zero _
    rw [h1, div_mul_div hc_ne hsc_ne]
  have hden_lt : S r1 + C x < S r2 + C x := by
    rw [OrderedField.add_comm (S r1), OrderedField.add_comm (S r2)]
    exact add_lt_add_left hS_lt (C x)
  have hfrac_lt : C x / (S r2 + C x) < C x / (S r1 + C x) :=
    div_lt_div_of_pos_left hc hsc1 hden_lt
  have hsub_lt : 1 - C x / (S r1 + C x) < 1 - C x / (S r2 + C x) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_lt_add_left (neg_lt_neg hfrac_lt) 1
  have hpos_coef : 0 < two / C x := div_pos two_pos hc
  have hnegQ_lt : -(Q_1 r1 x) < -(Q_1 r2 x) := by
    rw [hdecomp r1, hdecomp r2]
    exact mul_lt_mul_of_pos_left hsub_lt hpos_coef
  have hres := neg_lt_neg hnegQ_lt
  rwa [neg_neg, neg_neg] at hres

end PointwiseBounds

section DerivativeInR

variable {R : Type} [HyperbolicField R] [DiffOps R]

/-- Global `R`-derivative formula:
    `d/dR Q_{1,R}(x) = -4 * sinh R * cosh R / (S(R) + cosh^2 x)^2`. -/
def Q_1_dR (r x : R) : R :=
  -(four * sh r * ch r) / ((S r + C x) * (S r + C x))

/-- Exact `R`-derivative of `S(R) = sinh^2(R)` is `2 * sinh R * cosh R`. -/
theorem S_hasDeriv : DiffOps.HasDeriv (S (R := R)) (fun r => two * sh r * ch r) := by
  have hd := DiffOps.hasDeriv_mul (R := R) DiffOps.hasDeriv_sh DiffOps.hasDeriv_sh
  apply DiffOps.hasDeriv_congr (fun _ => rfl) _ hd
  intro r
  unfold two
  rw [OrderedField.mul_comm (ch r) (sh r), right_distrib (1 : R) 1, OrderedField.one_mul,
      right_distrib (sh r) (sh r)]

/-- Exact `R`-derivative `HasDeriv (fun r => Q_1 r x) (fun r => Q_1_dR r x)` for every fixed `x`. -/
theorem Q_1_hasDeriv_R (x : R) :
    DiffOps.HasDeriv (fun r => Q_1 r x) (fun r => Q_1_dR r x) := by
  have hS := S_hasDeriv (R := R)
  have hnum : DiffOps.HasDeriv (fun (r : R) => -(two * S r)) (fun (r : R) => -(two * (two * sh r * ch r))) := by
    apply DiffOps.hasDeriv_neg
    have hm := DiffOps.hasDeriv_mul (DiffOps.hasDeriv_const (two (R := R))) hS
    apply DiffOps.hasDeriv_congr (fun _ => rfl) _ hm
    intro r; rw [zero_mul, OrderedField.zero_add]
  have hden : DiffOps.HasDeriv (fun r => C x * (S r + C x)) (fun r => C x * (two * sh r * ch r)) := by
    have hsc := DiffOps.hasDeriv_add hS (DiffOps.hasDeriv_const (C x))
    have hsc' := DiffOps.hasDeriv_congr (fun _ => rfl) (fun r => add_zero _) hsc
    have hm := DiffOps.hasDeriv_mul (DiffOps.hasDeriv_const (C x)) hsc'
    apply DiffOps.hasDeriv_congr (fun _ => rfl) _ hm
    intro r; rw [zero_mul, OrderedField.zero_add]
  have hd := DiffOps.hasDeriv_div hnum hden (fun r => mul_ne_zero (C_ne_zero x) (S_plus_C_ne_zero r x))
  apply DiffOps.hasDeriv_congr (fun _ => rfl) _ hd
  intro r
  unfold Q_1_dR
  have hc : C x ≠ 0 := C_ne_zero x
  have hc2 : C x * C x ≠ 0 := mul_ne_zero hc hc
  have hsc2 : (S r + C x) * (S r + C x) ≠ 0 := S_plus_C_sq_ne_zero r x
  have hden_sq : (C x * (S r + C x)) * (C x * (S r + C x)) = (C x * C x) * ((S r + C x) * (S r + C x)) := by ac_rfl
  have hnum_simp : -(two * (two * sh r * ch r)) * (C x * (S r + C x))
      - -(two * S r) * (C x * (two * sh r * ch r))
      = -(C x * C x * (four * sh r * ch r)) := by
    have hfour : two (R := R) * two = four := rfl
    calc -(two * (two * sh r * ch r)) * (C x * (S r + C x))
          - -(two * S r) * (C x * (two * sh r * ch r))
        = (-(four * sh r * ch r) * C x * S r + -(four * sh r * ch r) * C x * C x)
          + (four * sh r * ch r * C x * S r) := by
            simp only [sub_eq_add_neg, OrderedField.left_distrib, neg_mul, neg_neg, ← hfour]
            ac_rfl
      _ = (-(four * sh r * ch r * C x * S r) + four * sh r * ch r * C x * S r)
          + -(C x * C x * (four * sh r * ch r)) := by
            have e1 : -(four * sh r * ch r) * C x * S r = -(four * sh r * ch r * C x * S r) := by
              rw [neg_mul, neg_mul]
            have e2 : -(four * sh r * ch r) * C x * C x = -(C x * C x * (four * sh r * ch r)) := by
              rw [neg_mul, neg_mul]; congr 1; ac_rfl
            rw [e1, e2, OrderedField.add_assoc, OrderedField.add_comm (-(C x * C x * (four * sh r * ch r))),
                ← OrderedField.add_assoc]
      _ = 0 + -(C x * C x * (four * sh r * ch r)) := by rw [OrderedField.add_left_neg]
      _ = -(C x * C x * (four * sh r * ch r)) := OrderedField.zero_add _
  rw [hnum_simp, hden_sq, ← neg_div, ← neg_div]
  congr 1
  exact (div_expand_left hsc2 hc2).symm

omit [DiffOps R] in
/-- Global strict negativity of `d Q_{1,R}/dR < 0` for ALL `R > 0` and ALL `x`. -/
theorem Q_1_dR_neg {r : R} (hr : 0 < r) (x : R) : Q_1_dR r x < 0 := by
  unfold Q_1_dR
  have hnum : -(four * sh r * ch r) < 0 :=
    neg_neg_of_pos (mul_pos (mul_pos four_pos (HyperbolicField.sh_pos r hr)) (ch_pos r))
  exact div_neg_of_neg_of_pos hnum (S_plus_C_sq_pos r x)

/-- Strict anti-monotonicity derived via `Q_1_dR < 0` and calculus monotonicity. -/
theorem Q_1_strictAnti_via_deriv {r1 r2 : R} (hr1 : 0 < r1) (h12 : r1 < r2) (x : R) :
    Q_1 r2 x < Q_1 r1 x :=
  DiffOps.strictAnti_of_neg_deriv (Q_1_hasDeriv_R x) (fun _ hr => Q_1_dR_neg hr x) hr1 h12

end DerivativeInR

/-! ## Spectral Comparison, Count, and Global Monotonicity -/

section SpectralTheory

variable {R : Type} [HyperbolicField R]

/-- Abstract Hilbert/Rayleigh spectral setup on `L^2(R)` for `H_1(R) = -d_x^2 + Q_{1,R}`
    and the Pöschl-Teller comparison operator `H_{PT} = -d_x^2 - 2 sech^2(x)`. -/
structure SpectralModel (R : Type) [HyperbolicField R] where
  Fn : Type
  zeroFn : Fn
  addFn : Fn → Fn → Fn
  smulFn : R → Fn → Fn
  sechFn : Fn
  sech_ne_zero : sechFn ≠ zeroFn
  normSq : Fn → R
  normSq_nonneg : ∀ f, 0 ≤ normSq f
  normSq_pos : ∀ {f}, f ≠ zeroFn → 0 < normSq f
  inner : Fn → Fn → R
  kinSq : Fn → R
  kinSq_nonneg : ∀ f, 0 ≤ kinSq f
  -- Potential energy form `int V(x) f(x)^2 dx` restricted to admissible potentials
  Admissible : (R → R) → Prop
  admissible_sech2 : Admissible (fun x => -(two * sech2 x))
  admissible_Q1 : ∀ r : R, 0 < r → Admissible (Q_1 r)
  admissible_V1 : ∀ r : R, 0 < r → Admissible (V_1 r)
  potForm : (R → R) → Fn → R
  potForm_lt : ∀ {V₁ V₂ : R → R} {f : Fn},
    Admissible V₁ → Admissible V₂ →
    f ≠ zeroFn → (∀ x, V₁ x < V₂ x) → potForm V₁ f < potForm V₂ f
  -- Pöschl-Teller min-max lemma via `B = d + tanh`, `B B^* = -d^2 + 1 >= 1`:
  -- Any nonzero function orthogonal to the `sech` ground state has `⟨f, H_{PT} f⟩ ≥ 0`.
  pt_orth_nonneg : ∀ {f : Fn}, f ≠ zeroFn → inner f sechFn = 0 →
    0 ≤ kinSq f + potForm (fun x => -(two * sech2 x)) f
  -- Subspace orthogonality: any two linearly independent functions admit explicit
  -- coefficients `(c₁, c₂) ≠ (0, 0)` whose linear combination in `span {f₁, f₂}`
  -- is nonzero and orthogonal to `sech`.
  lin_indep_orth_sech : ∀ (f₁ f₂ : Fn), f₁ ≠ zeroFn → f₂ ≠ zeroFn →
    (∀ c₁ c₂ : R, addFn (smulFn c₁ f₁) (smulFn c₂ f₂) = zeroFn → c₁ = 0 ∧ c₂ = 0) →
    ∃ c₁ c₂ : R, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      addFn (smulFn c₁ f₁) (smulFn c₂ f₂) ≠ zeroFn ∧
      inner (addFn (smulFn c₁ f₁) (smulFn c₂ f₂)) sechFn = 0
  -- Ground-state eigenvalue `omega_D^2(R)` of `L_{1,R} = 1 + H_1(R)` and Rayleigh principle:
  omega2 : R → R
  groundState : R → Fn
  groundState_ne_zero : ∀ r, 0 < r → groundState r ≠ zeroFn
  groundState_rayleigh : ∀ r, 0 < r →
    kinSq (groundState r) + potForm (V_1 r) (groundState r) = omega2 r * normSq (groundState r)
  rayleigh_min : ∀ r, 0 < r → ∀ f : Fn,
    omega2 r * normSq f ≤ kinSq f + potForm (V_1 r) f

/-- **Theorem (At Most 1 Bound State in `(0, 1)`):**
    For every `R > 0`, `L_{1,R}` cannot have two linearly independent bound states
    with Rayleigh energy `< 1` (i.e., `H_{1,R}` has no 2D subspace `span {f₁, f₂}`
    on which the quadratic form is strictly negative). -/
theorem at_most_one_bound_state_below_one (M : SpectralModel R) {r : R} (hr : 0 < r)
    (f₁ f₂ : M.Fn) (hf₁ : f₁ ≠ M.zeroFn) (hf₂ : f₂ ≠ M.zeroFn)
    (hli : ∀ c₁ c₂ : R, M.addFn (M.smulFn c₁ f₁) (M.smulFn c₂ f₂) = M.zeroFn → c₁ = 0 ∧ c₂ = 0)
    (hneg_on_span : ∀ c₁ c₂ : R,
      let f := M.addFn (M.smulFn c₁ f₁) (M.smulFn c₂ f₂)
      f ≠ M.zeroFn → M.kinSq f + M.potForm (Q_1 r) f < 0) :
    False := by
  obtain ⟨c₁, c₂, _, hfnz, horth⟩ := M.lin_indep_orth_sech f₁ f₂ hf₁ hf₂ hli
  let f := M.addFn (M.smulFn c₁ f₁) (M.smulFn c₂ f₂)
  have hpt : 0 ≤ M.kinSq f + M.potForm (fun x => -(two * sech2 x)) f :=
    M.pt_orth_nonneg hfnz horth
  have hpot : M.potForm (fun x => -(two * sech2 x)) f < M.potForm (Q_1 r) f :=
    M.potForm_lt M.admissible_sech2 (M.admissible_Q1 r hr) hfnz (neg_two_sech2_lt_Q_1 hr)
  have hH1_pos : 0 < M.kinSq f + M.potForm (Q_1 r) f := by
    have hlt := add_lt_add_left hpot (M.kinSq f)
    exact lt_of_le_of_lt hpt hlt
  exact lt_irrefl 0 (lt_trans hH1_pos (hneg_on_span c₁ c₂ hfnz))

/-- Clean contradiction formulation of `L_{1,R}` having at most 1 bound state below `1`:
    any nonzero state orthogonal to `sech` has strictly positive shifted energy `⟨f, H_{1,R} f⟩ > 0`. -/
theorem H1_orth_sech_pos (M : SpectralModel R) {r : R} (hr : 0 < r) {f : M.Fn}
    (hfnz : f ≠ M.zeroFn) (horth : M.inner f M.sechFn = 0) :
    0 < M.kinSq f + M.potForm (Q_1 r) f := by
  have hpt : 0 ≤ M.kinSq f + M.potForm (fun x => -(two * sech2 x)) f :=
    M.pt_orth_nonneg hfnz horth
  have hpot : M.potForm (fun x => -(two * sech2 x)) f < M.potForm (Q_1 r) f :=
    M.potForm_lt M.admissible_sech2 (M.admissible_Q1 r hr) hfnz (neg_two_sech2_lt_Q_1 hr)
  exact lt_of_le_of_lt hpt (add_lt_add_left hpot (M.kinSq f))

/-- **Global Strict Monotonicity Theorem:**
    For ALL `0 < R_1 < R_2`, `omega_D^2(R_2) < omega_D^2(R_1)`. -/
theorem omega_D_sq_strictAnti (M : SpectralModel R) {r1 r2 : R} (hr1 : 0 < r1) (h12 : r1 < r2) :
    M.omega2 r2 < M.omega2 r1 := by
  have hr2 : 0 < r2 := lt_trans hr1 h12
  let psi1 := M.groundState r1
  have hnz : psi1 ≠ M.zeroFn := M.groundState_ne_zero r1 hr1
  have hnorm : 0 < M.normSq psi1 := M.normSq_pos hnz
  have hmin : M.omega2 r2 * M.normSq psi1 ≤ M.kinSq psi1 + M.potForm (V_1 r2) psi1 :=
    M.rayleigh_min r2 hr2 psi1
  have hV_lt : ∀ x, V_1 r2 x < V_1 r1 x := fun x => by
    unfold V_1; exact add_lt_add_left (Q_1_strictAnti_direct hr1 h12 x) 1
  have hpot : M.potForm (V_1 r2) psi1 < M.potForm (V_1 r1) psi1 :=
    M.potForm_lt (M.admissible_V1 r2 hr2) (M.admissible_V1 r1 hr1) hnz hV_lt
  have hray1 : M.kinSq psi1 + M.potForm (V_1 r1) psi1 = M.omega2 r1 * M.normSq psi1 :=
    M.groundState_rayleigh r1 hr1
  have hstrict : M.omega2 r2 * M.normSq psi1 < M.omega2 r1 * M.normSq psi1 := by
    have hlt := lt_of_le_of_lt hmin (add_lt_add_left hpot (M.kinSq psi1))
    rwa [hray1] at hlt
  apply lt_of_not_le
  intro hle
  have hge := mul_le_mul_of_nonneg_left hle (le_of_lt hnorm)
  rw [OrderedField.mul_comm (M.normSq psi1), OrderedField.mul_comm (M.normSq psi1)] at hge
  exact not_le_of_gt hstrict hge

/-- **Global Uniqueness Theorem:**
    At most one `R > 0` satisfies `omega_D^2(R) = 1 / 4` (or any target `E`). -/
theorem at_most_one_crossing (M : SpectralModel R) (E_target : R) {r1 r2 : R}
    (hr1 : 0 < r1) (hr2 : 0 < r2)
    (he1 : M.omega2 r1 = E_target) (he2 : M.omega2 r2 = E_target) :
    r1 = r2 := by
  rcases OrderedField.le_total r1 r2 with hle | hle
  · by_cases hge : r2 ≤ r1
    · exact OrderedField.le_antisymm hle hge
    · have hlt : r1 < r2 := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hle, hge⟩
      have hω := omega_D_sq_strictAnti M hr1 hlt
      rw [he1, he2] at hω
      exact absurd hω (lt_irrefl E_target)
  · by_cases hge : r1 ≤ r2
    · exact OrderedField.le_antisymm hge hle
    · have hlt : r2 < r1 := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hle, hge⟩
      have hω := omega_D_sq_strictAnti M hr2 hlt
      rw [he1, he2] at hω
      exact absurd hω (lt_irrefl E_target)

end SpectralTheory

end DsgHalfHarmonic
