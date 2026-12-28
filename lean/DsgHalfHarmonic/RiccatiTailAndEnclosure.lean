import DsgHalfHarmonic.ComparisonAndMonotonicity

/-!
# DsgHalfHarmonic.RiccatiTailAndEnclosure

Riccati tail positivity and non-oscillation on `[X_*, infty)` (proved from
IVT first-zero and MVT positive-derivative monotonicity via `CalculusBridge`),
Green's identity bracketing for `omega_D^2(R_lo) > 1/4` and `omega_D^2(R_hi) < 1/4`
bound explicitly to the normalized even IVP shot `IsHalfHarmonicShot`, global
uniqueness + enclosure assembly `R_* in (R_lo, R_hi)` on `(0, infty)`, and
concrete `ExactRat.Q` non-vacuity / consistency witnesses.
-/

namespace DsgHalfHarmonic

section RiccatiAndEnclosure

variable {R : Type} [HyperbolicField R] [DiffOps R]

omit [DiffOps R] in
theorem le_of_not_lt {a b : R} (h : ¬ (a < b)) : b ≤ a := by
  by_cases hba : b ≤ a
  · exact hba
  · exact absurd (lt_of_not_le hba) h

/-- Target energy `1 / 4` (half-harmonic threshold `omega_D^2 = 1/4`). -/
def quarter : R := 1 / four

/-- Shifted potential `q_half(R, x) = 3/4 + Q_{1,R}(x)` for `(L_{1,R} - 1/4) v = 0`,
    i.e., `v'' = q_half * v`. -/
def q_half (r x : R) : R := (three / four) + Q_1 r x

omit [DiffOps R] in
theorem quarter_pos : (0 : R) < quarter := div_pos zero_lt_one four_pos

omit [DiffOps R] in
theorem three_quarters_add_quarter : three / four + quarter = (1 : R) := by
  unfold quarter
  rw [div_add_div_same]
  have h4 : three (R := R) + 1 = four := by
    unfold three four two
    simp only [OrderedField.left_distrib, mul_one, OrderedField.add_assoc]
  rw [h4]
  exact div_self four_ne_zero

omit [DiffOps R] in
theorem V1_sub_quarter_eq_q_half (r x : R) : V_1 r x - quarter = q_half r x := by
  unfold V_1 q_half
  rw [← three_quarters_add_quarter (R := R)]
  calc three / four + quarter + Q_1 r x - quarter
      = (three / four + Q_1 r x) + (quarter + -quarter) := by rw [sub_eq_add_neg]; ac_rfl
    _ = (three / four + Q_1 r x) + 0 := by rw [add_right_neg]
    _ = three / four + Q_1 r x := add_zero _

omit [DiffOps R] in
/-- **Tail Potential Lemma (Uniformly Positive on `[X_*, infty)`):**
    For any `r > 0` and `x` where `Q_{1,r}(x) > -3/4`, we have `0 < q_half r x < 3/4`. -/
theorem q_half_pos_and_lt_three_quarters {r x : R} (hr : 0 < r)
    (htail : -(three / four) < Q_1 r x) :
    0 < q_half r x ∧ q_half r x < three / four := by
  unfold q_half
  constructor
  · have h := add_lt_add_left htail (three / four)
    rwa [add_right_neg] at h
  · have hq := Q_1_lt_zero hr x
    have h := add_lt_add_left hq (three / four)
    rwa [add_zero] at h

omit [DiffOps R] in
/-- **Explicit `sech^4` Tail Lower Bound on `Q_{1,R}`:**
    For every `r > 0` and `x`, `-(two * S r) / (C x * C x) < Q_1 r x`. -/
theorem neg_two_S_div_C_sq_lt_Q_1 {r : R} (hr : 0 < r) (x : R) :
    -(two * S r) / (C x * C x) < Q_1 r x := by
  unfold Q_1
  have hs : 0 < two * S r := mul_pos two_pos (S_pos hr)
  have hcc : 0 < C x * C x := mul_pos (C_pos x) (C_pos x)
  have hden_lt : C x * C x < C x * (S r + C x) := by
    apply mul_lt_mul_of_pos_left _ (C_pos x)
    have h0 : 0 + C x < S r + C x := by
      rw [OrderedField.add_comm 0, OrderedField.add_comm (S r)]
      exact add_lt_add_left (S_pos hr) (C x)
    rwa [OrderedField.zero_add] at h0
  have hdiv := div_lt_div_of_pos_left hs hcc hden_lt
  have hneg := neg_lt_neg hdiv
  rwa [neg_div, neg_div] at hneg

omit [DiffOps R] in
theorem q_half_pos_of_tail_bound {r x : R} (hr : 0 < r)
    (hbound : (two * S r) / (C x * C x) < three / four) :
    0 < q_half r x := by
  have h1 : -(three / four) < -(two * S r) / (C x * C x) := by
    rw [← neg_div]
    exact neg_lt_neg hbound
  exact (q_half_pos_and_lt_three_quarters hr (lt_trans h1 (neg_two_S_div_C_sq_lt_Q_1 hr x))).1

/-- Pure 1D real-calculus bridge (IVT first-zero, MVT strict monotonicity, and closure
    non-negativity), separated cleanly from spectral/Green's identity assumptions. -/
structure CalculusBridge (R : Type) [HyperbolicField R] [DiffOps R] where
  ivt_first_nonpos : ∀ {g g' : R → R} {a b : R},
    DiffOps.HasDeriv g g' → a < b → 0 < g a → g b ≤ 0 →
    ∃ c : R, a < c ∧ c ≤ b ∧ g c ≤ 0 ∧ (∀ x, a ≤ x → x < c → 0 < g x)
  strictMono_on_of_pos_deriv : ∀ {f f' : R → R} {a b : R},
    DiffOps.HasDeriv f f' → a < b → (∀ x, a ≤ x → x ≤ b → 0 < f' x) → f a < f b
  le_on_closure_of_pos_deriv : ∀ {f f' : R → R} {a c : R},
    DiffOps.HasDeriv f f' → a < c → (∀ x, a ≤ x → x < c → 0 < f' x) →
    ∀ x, a ≤ x → x ≤ c → f a ≤ f x

/-- Normalized even initial-value shot `(v, v')` solving `-v'' + (1 + Q_{1,r} - 1/4) v = 0`,
    i.e., `v'' = q_half r * v`, with `v(0) = 1` and `v'(0) = 0`. -/
def IsHalfHarmonicShot (r : R) (v v' : R → R) : Prop :=
  v 0 = 1 ∧ v' 0 = 0 ∧
  DiffOps.HasDeriv v v' ∧
  DiffOps.HasDeriv v' (fun x => q_half r x * v x)

/-- Spectral-boundary Green's identity and eigenvalue-IVT bridge for `M : SpectralModel R`.
    Both Green implications bind `(v, v')` explicitly to `IsHalfHarmonicShot r v v'`,
    and the lower implication carries the tail derivative condition `0 < v' x`. -/
structure SpectralBoundaryBridge (R : Type) [HyperbolicField R] [DiffOps R] (M : SpectralModel R) where
  greens_lower_gt_quarter : ∀ {r X_star v_min : R} {v v' : R → R},
    0 < r → 0 < X_star → 0 < v_min →
    IsHalfHarmonicShot r v v' →
    (∀ x, 0 ≤ x → 0 < v x) →
    (∀ x, X_star ≤ x → v_min ≤ v x ∧ 0 < v' x) →
    quarter < M.omega2 r
  greens_upper_lt_quarter : ∀ {r X_star x_neg : R} {v v' : R → R},
    0 < r → 0 < x_neg → x_neg < X_star →
    IsHalfHarmonicShot r v v' →
    v x_neg < 0 →
    M.omega2 r < quarter
  omega2_ivt : ∀ {r_lo r_hi E_target : R},
    0 < r_lo → r_lo < r_hi →
    E_target < M.omega2 r_lo → M.omega2 r_hi < E_target →
    ∃ r_star : R, r_lo < r_star ∧ r_star < r_hi ∧ M.omega2 r_star = E_target

/-- Combined analytic bridge pairing `CalculusBridge R` and `SpectralBoundaryBridge R M`. -/
structure OdeBridge (R : Type) [HyperbolicField R] [DiffOps R] (M : SpectralModel R) where
  calcBridge : CalculusBridge R
  specBridge : SpectralBoundaryBridge R M

/-- **Riccati Tail Non-Oscillation & Positivity Theorem (Proved via IVT + MVT):**
    Depends ONLY on `CalculusBridge R` (no spectral model or Green's identity).
    If `v, v'` solve `v'' = q_half r * v`, with `v(X_*) > 0`, `v'(X_*) > 0`, and
    `2*S(r)/cosh^4(x) < 3/4` for all `x ≥ X_*`, then for ALL `x ≥ X_*`:
    `v'(x) > 0` and `v(x) ≥ v(X_*) > 0`. -/
theorem riccati_tail_stays_positive (CB : CalculusBridge R)
    {r X_star : R} (hr : 0 < r) {v v' : R → R}
    (hv : DiffOps.HasDeriv v v')
    (hv' : DiffOps.HasDeriv v' (fun x => q_half r x * v x))
    (hvX : 0 < v X_star) (hvpX : 0 < v' X_star)
    (htail_q : ∀ x, X_star ≤ x → (two * S r) / (C x * C x) < three / four) :
    ∀ x, X_star ≤ x → 0 < v x ∧ 0 < v' x ∧ v X_star ≤ v x := by
  have hvp_pos : ∀ x, X_star ≤ x → 0 < v' x := by
    intro b hXb
    by_cases hgt : 0 < v' b
    · exact hgt
    · have hle : v' b ≤ 0 := le_of_not_lt hgt
      have hX_lt_b : X_star < b := by
        rcases OrderedField.le_total b X_star with hbX | _
        · have heq : b = X_star := OrderedField.le_antisymm hbX hXb
          rw [heq] at hle
          exact absurd (lt_of_lt_of_le hvpX hle) (lt_irrefl 0)
        · exact (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hXb, fun hbX => by
            have heq : b = X_star := OrderedField.le_antisymm hbX hXb
            rw [heq] at hle
            exact absurd (lt_of_lt_of_le hvpX hle) (lt_irrefl 0)⟩
      obtain ⟨c, hXc, _, hvc_le, hvp_open⟩ := CB.ivt_first_nonpos hv' hX_lt_b hvpX hle
      have hv_ge : ∀ x, X_star ≤ x → x ≤ c → v X_star ≤ v x :=
        CB.le_on_closure_of_pos_deriv hv hXc hvp_open
      have hv_pos_on : ∀ x, X_star ≤ x → x ≤ c → 0 < v x :=
        fun x hx1 hx2 => lt_of_lt_of_le hvX (hv_ge x hx1 hx2)
      have hvpp_pos_on : ∀ x, X_star ≤ x → x ≤ c → 0 < q_half r x * v x := by
        intro x hx1 hx2
        exact mul_pos (q_half_pos_of_tail_bound hr (htail_q x hx1)) (hv_pos_on x hx1 hx2)
      have hinc := CB.strictMono_on_of_pos_deriv hv' hXc hvpp_pos_on
      have hbad := lt_of_lt_of_le (lt_trans hvpX hinc) hvc_le
      exact absurd hbad (lt_irrefl 0)
  intro x hx
  have hv_ge : v X_star ≤ v x := by
    by_cases heq : x ≤ X_star
    · rw [OrderedField.le_antisymm heq hx]; exact OrderedField.le_refl _
    · have hX_lt_x : X_star < x := lt_of_not_le heq
      exact le_of_lt (CB.strictMono_on_of_pos_deriv hv hX_lt_x (fun t ht _ => hvp_pos t ht))
  exact ⟨lt_of_lt_of_le hvX hv_ge, hvp_pos x hx, hv_ge⟩

/-- **Main Global Existence, Uniqueness, and Certified Enclosure Theorem:**
    Given:
    1. `0 < R_lo < R_hi`,
    2. Lower endpoint `R_lo`: normalized even IVP shot `(v_lo, v_lo')` satisfying
       `IsHalfHarmonicShot R_lo v_lo v_lo'`, `v_lo > 0` on `[0, X_lo]`, `v_lo'(X_lo) > 0`,
       and tail bound `2*S(R_lo)/cosh^4(x) < 3/4` for all `x ≥ X_lo`,
    3. Upper endpoint `R_hi`: normalized even IVP shot `(v_hi, v_hi')` satisfying
       `IsHalfHarmonicShot R_hi v_hi v_hi'` and `v_hi(x_neg) < 0` for some `0 < x_neg < X_hi`,
    then there exists a **globally unique** `R_* ∈ (0, infty)` with `omega_D^2(R_*) = 1/4`,
    and it satisfies the strict enclosure `R_lo < R_* < R_hi`. -/
theorem dsg_global_half_harmonic_uniqueness_and_enclosure
    (M : SpectralModel R) (B : OdeBridge R M)
    {R_lo R_hi X_lo X_hi x_neg : R}
    (hR_lo_pos : 0 < R_lo) (hR_ord : R_lo < R_hi)
    (hX_lo_pos : 0 < X_lo) (hx_neg_pos : 0 < x_neg) (hx_neg_lt : x_neg < X_hi)
    (v_lo v_lo' v_hi v_hi' : R → R)
    (hv_lo_shot : IsHalfHarmonicShot R_lo v_lo v_lo')
    (hv_lo_compact : ∀ x, 0 ≤ x → x ≤ X_lo → 0 < v_lo x)
    (hv_lo_X : 0 < v_lo X_lo) (hvp_lo_X : 0 < v_lo' X_lo)
    (htail_q : ∀ x, X_lo ≤ x → (two * S R_lo) / (C x * C x) < three / four)
    (hv_hi_shot : IsHalfHarmonicShot R_hi v_hi v_hi')
    (hv_hi_neg : v_hi x_neg < 0) :
    ∃ r_star : R, 0 < r_star ∧ M.omega2 r_star = quarter ∧
      R_lo < r_star ∧ r_star < R_hi ∧
      (∀ r' : R, 0 < r' → M.omega2 r' = quarter → r' = r_star) := by
  have htail := riccati_tail_stays_positive B.calcBridge hR_lo_pos
    hv_lo_shot.2.2.1 hv_lo_shot.2.2.2 hv_lo_X hvp_lo_X htail_q
  have hv_lo_all : ∀ x, 0 ≤ x → 0 < v_lo x := by
    intro x hx0
    rcases OrderedField.le_total x X_lo with hle | hge
    · exact hv_lo_compact x hx0 hle
    · exact (htail x hge).1
  have hv_lo_tail : ∀ x, X_lo ≤ x → v_lo X_lo ≤ v_lo x ∧ 0 < v_lo' x :=
    fun x hx => ⟨(htail x hx).2.2, (htail x hx).2.1⟩
  have h_gt : quarter < M.omega2 R_lo :=
    B.specBridge.greens_lower_gt_quarter hR_lo_pos hX_lo_pos hv_lo_X hv_lo_shot hv_lo_all hv_lo_tail
  have h_lt : M.omega2 R_hi < quarter :=
    B.specBridge.greens_upper_lt_quarter (lt_trans hR_lo_pos hR_ord) hx_neg_pos hx_neg_lt hv_hi_shot hv_hi_neg
  obtain ⟨r_star, hr_lo_lt, hr_lt_hi, h_eq⟩ := B.specBridge.omega2_ivt hR_lo_pos hR_ord h_gt h_lt
  have hr_pos : 0 < r_star := lt_trans hR_lo_pos hr_lo_lt
  refine ⟨r_star, hr_pos, h_eq, hr_lo_lt, hr_lt_hi, ?_⟩
  intro r' hr'pos hr'eq
  exact at_most_one_crossing M quarter hr'pos hr_pos hr'eq h_eq

/-- Explicit rejection of the former constant-function counterexamples (`v = -1` and
    `v = 1, v' = 0`) under the normalized IVP shot predicate `IsHalfHarmonicShot`. -/
theorem const_neg_one_not_shot (r : R) (v' : R → R) :
    ¬ IsHalfHarmonicShot r (fun _ => (-1 : R)) v' := by
  intro h
  have h01 : (0 : R) < 1 := zero_lt_one
  have hn1 : (-1 : R) < 0 := neg_neg_of_pos h01
  have hlt : (-1 : R) < 1 := lt_trans hn1 h01
  exact ne_of_lt hlt h.1

theorem const_one_zero_not_shot (CB : CalculusBridge R) {r a b : R} (hab : a < b)
    (hpos : ∀ t, a ≤ t → t ≤ b → 0 < q_half r t) :
    ¬ IsHalfHarmonicShot r (fun _ => (1 : R)) (fun _ => (0 : R)) := by
  intro h
  have h00 : (0 : R) < 0 :=
    CB.strictMono_on_of_pos_deriv h.2.2.2 hab (fun t ht1 ht2 => by
      have hqt := hpos t ht1 ht2
      rwa [mul_one])
  exact lt_irrefl 0 h00

end RiccatiAndEnclosure

/-! ## Concrete Algebraic Non-Vacuity Witnesses (`ExactRat.Q` and `QSqrt2`) -/

namespace ConsistencyWitness

open ExactRat

section AlgebraicModel

variable {R : Type} [OrderedField R]

private theorem neg_div_alg (a b : R) : -(a / b) = (-a) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem inv_ne_zero_alg {a : R} (ha : a ≠ 0) : OrderedField.inv a ≠ 0 := by
  intro hz
  have h1 := OrderedField.mul_inv_cancel a ha
  rw [hz, mul_zero] at h1
  exact OrderedField.zero_ne_one h1

private theorem inv_mul_inv_alg {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    OrderedField.inv a * OrderedField.inv b = OrderedField.inv (a * b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : (a * b) * (OrderedField.inv a * OrderedField.inv b) = 1 := by
    calc (a * b) * (OrderedField.inv a * OrderedField.inv b)
        = (a * OrderedField.inv a) * (b * OrderedField.inv b) := by ac_rfl
      _ = 1 * 1 := by rw [OrderedField.mul_inv_cancel a ha, OrderedField.mul_inv_cancel b hb]
      _ = 1 := mul_one 1
  calc OrderedField.inv a * OrderedField.inv b
      = 1 * (OrderedField.inv a * OrderedField.inv b) := (OrderedField.one_mul _).symm
    _ = (OrderedField.inv (a * b) * (a * b)) * (OrderedField.inv a * OrderedField.inv b) := by
          rw [inv_mul_cancel hab]
    _ = OrderedField.inv (a * b) * ((a * b) * (OrderedField.inv a * OrderedField.inv b)) := by
          rw [OrderedField.mul_assoc]
    _ = OrderedField.inv (a * b) * 1 := by rw [h1]
    _ = OrderedField.inv (a * b) := mul_one _

private theorem div_mul_div_alg {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc (a * OrderedField.inv b) * (c * OrderedField.inv d)
      = (a * c) * (OrderedField.inv b * OrderedField.inv d) := by ac_rfl
    _ = (a * c) * OrderedField.inv (b * d) := by rw [inv_mul_inv_alg hb hd]

private theorem div_sub_div_same_alg (a b c : R) : a / c - b / c = (a - b) / c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ← neg_mul, ← right_distrib]

private theorem div_expand_right_alg {a b c : R} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / b = (a * c) / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_mul_inv_alg hb hc]
  calc a * OrderedField.inv b
      = a * ((c * OrderedField.inv c) * OrderedField.inv b) := by
          rw [OrderedField.mul_inv_cancel c hc, OrderedField.one_mul]
    _ = (a * c) * (OrderedField.inv b * OrderedField.inv c) := by ac_rfl

private theorem div_expand_left_alg {a b c : R} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / b = (c * a) / (c * b) := by
  rw [OrderedField.mul_comm c a, OrderedField.mul_comm c b]
  exact div_expand_right_alg hb hc

private theorem zero_div_alg (b : R) : (0 : R) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem eq_of_sub_eq_zero_alg {a b : R} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rwa [sub_add_cancel, OrderedField.zero_add] at h1

private noncomputable def absAlg (x : R) : R :=
  letI := Classical.propDecidable
  if (0 : R) ≤ x then x else -x

private theorem absAlg_nonneg (x : R) : (0 : R) ≤ absAlg x := by
  unfold absAlg
  letI := Classical.propDecidable
  by_cases h : (0 : R) ≤ x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact le_of_lt (neg_pos_of_neg (lt_of_not_le h))

private theorem absAlg_sq (x : R) : absAlg x * absAlg x = x * x := by
  unfold absAlg
  letI := Classical.propDecidable
  by_cases h : (0 : R) ≤ x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    exact neg_mul_neg x x

private theorem absAlg_of_nonneg {x : R} (hx : 0 ≤ x) : absAlg x = x := by
  unfold absAlg
  letI := Classical.propDecidable
  simp only [hx, ↓reduceIte]

private theorem absAlg_of_neg {x : R} (hx : x < 0) : absAlg x = -x := by
  unfold absAlg
  letI := Classical.propDecidable
  have h : ¬ ((0 : R) ≤ x) := not_le_of_gt hx
  simp only [h, ↓reduceIte]

private theorem absAlg_neg (x : R) : absAlg (-x) = absAlg x := by
  rcases OrderedField.le_total 0 x with hx | hx
  · by_cases hx0 : x ≤ 0
    · have heq : x = 0 := OrderedField.le_antisymm hx0 hx
      rw [heq, neg_zero]
    · have hxp : 0 < x := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hx, hx0⟩
      rw [absAlg_of_nonneg hx, absAlg_of_neg (neg_neg_of_pos hxp), neg_neg]
  · rw [absAlg_of_nonneg (by have := neg_le_neg hx; rwa [neg_zero] at this)]
    by_cases hx0 : 0 ≤ x
    · have heq : x = 0 := OrderedField.le_antisymm hx hx0
      rw [heq, neg_zero, absAlg_of_nonneg (OrderedField.le_refl 0)]
    · rw [absAlg_of_neg (lt_of_not_le hx0)]

private noncomputable def shAlg (x : R) : R :=
  ((1 + 1) * x * (1 + absAlg x)) / (1 + (1 + 1) * absAlg x)

private noncomputable def chAlg (x : R) : R :=
  (1 + (1 + 1) * absAlg x + (1 + 1) * (x * x)) / (1 + (1 + 1) * absAlg x)

private theorem denAlg_pos (x : R) : (0 : R) < 1 + (1 + 1) * absAlg x := by
  have h1 : (0 : R) ≤ (1 + 1) * absAlg x :=
    OrderedField.mul_nonneg (le_of_lt zero_lt_two) (absAlg_nonneg x)
  exact add_pos_of_pos_of_nonneg zero_lt_one h1

private theorem denAlg_ne_zero (x : R) : (1 : R) + (1 + 1) * absAlg x ≠ 0 :=
  ne_of_gt (denAlg_pos x)

private theorem shAlg_neg (x : R) : shAlg (-x) = -shAlg x := by
  unfold shAlg
  rw [absAlg_neg x, mul_neg, neg_mul, ← neg_div_alg]

private theorem shAlg_strictMono_nonneg {a b : R} (ha : 0 ≤ a) (hab : a < b) :
    shAlg a < shAlg b := by
  have hb : 0 ≤ b := OrderedField.le_trans ha (le_of_lt hab)
  unfold shAlg
  rw [absAlg_of_nonneg ha, absAlg_of_nonneg hb]
  have hda : (0 : R) < 1 + (1 + 1) * a := by
    rw [← absAlg_of_nonneg ha]; exact denAlg_pos a
  have hdb : (0 : R) < 1 + (1 + 1) * b := by
    rw [← absAlg_of_nonneg hb]; exact denAlg_pos b
  apply lt_of_sub_pos
  have hsub :
      ((1 + 1) * b * (1 + b)) / (1 + (1 + 1) * b) -
      ((1 + 1) * a * (1 + a)) / (1 + (1 + 1) * a)
      = ((1 + 1) * (b - a) * (1 + a + b + (1 + 1) * (a * b))) /
        ((1 + (1 + 1) * b) * (1 + (1 + 1) * a)) := by
    rw [div_expand_right_alg (ne_of_gt hdb) (ne_of_gt hda),
        div_expand_left_alg (ne_of_gt hda) (ne_of_gt hdb),
        div_sub_div_same_alg]
    congr 1
    apply eq_of_sub_eq_zero_alg
    have hnum_id :
        ((1 + 1) * b * (1 + b)) * (1 + (1 + 1) * a) - ((1 + 1) * a * (1 + a)) * (1 + (1 + 1) * b)
        = (1 + 1) * ((b - a) * (1 + a + b + (1 + 1) * (a * b))) := by
      have p1 : (b * (1 + b)) * (1 + (1 + 1) * a)
          = b + b * b + (1 + 1) * (a * b) + (1 + 1) * (a * (b * b)) := by
        simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul, mul_one]; ac_rfl
      have p2 : (a * (1 + a)) * (1 + (1 + 1) * b)
          = a + a * a + (1 + 1) * (a * b) + (1 + 1) * (b * (a * a)) := by
        simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul, mul_one]; ac_rfl
      have hLHS : ((1 + 1) * b * (1 + b)) * (1 + (1 + 1) * a) - ((1 + 1) * a * (1 + a)) * (1 + (1 + 1) * b)
          = (1 + 1) * ((b * (1 + b)) * (1 + (1 + 1) * a) - (a * (1 + a)) * (1 + (1 + 1) * b)) := by
        rw [OrderedField.mul_assoc (1 + 1) b, OrderedField.mul_assoc (1 + 1) a,
            OrderedField.mul_assoc (1 + 1) (b * (1 + b)), OrderedField.mul_assoc (1 + 1) (a * (1 + a)),
            sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← OrderedField.left_distrib]
      rw [hLHS, p1, p2]
      congr 1
      have hsub1 : (b + b * b + (1 + 1) * (a * b) + (1 + 1) * (a * (b * b)))
                 - (a + a * a + (1 + 1) * (a * b) + (1 + 1) * (b * (a * a)))
          = (b - a) + (b * b - a * a) + (1 + 1) * (a * (b * b) - b * (a * a)) := by
        simp only [sub_eq_add_neg, neg_add, OrderedField.left_distrib, mul_neg]
        calc b + b * b + (1 + 1) * (a * b) + (1 + 1) * (a * (b * b))
             + (-a + -(a * a) + -((1 + 1) * (a * b)) + -((1 + 1) * (b * (a * a))))
            = (b + -a) + (b * b + -(a * a))
              + ((1 + 1) * (a * (b * b)) + -((1 + 1) * (b * (a * a))))
              + ((1 + 1) * (a * b) + -((1 + 1) * (a * b))) := by ac_rfl
          _ = (b + -a) + (b * b + -(a * a))
              + ((1 + 1) * (a * (b * b)) + -((1 + 1) * (b * (a * a)))) + 0 := by rw [add_right_neg]
          _ = (b + -a) + (b * b + -(a * a))
              + ((1 + 1) * (a * (b * b)) + -((1 + 1) * (b * (a * a)))) := add_zero _
      have hsq : b * b - a * a = (b - a) * (a + b) := by
        simp only [sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_mul]
        rw [OrderedField.mul_comm b a]
        calc b * b + -(a * a)
            = (b * b + -(a * a)) + 0 := (add_zero _).symm
          _ = (b * b + -(a * a)) + (a * b + -(a * b)) := by rw [add_right_neg]
          _ = a * b + -(a * a) + (b * b + -(a * b)) := by ac_rfl
      have hcub : a * (b * b) - b * (a * a) = (b - a) * (a * b) := by
        simp only [sub_eq_add_neg, right_distrib, neg_mul]
        ac_rfl
      rw [hsub1, hsq, hcub]
      have hfac : (b - a) + (b - a) * (a + b) + (1 + 1) * ((b - a) * (a * b))
          = (b - a) * (1 + a + b + (1 + 1) * (a * b)) := by
        calc (b - a) + (b - a) * (a + b) + (1 + 1) * ((b - a) * (a * b))
            = (b - a) * 1 + (b - a) * (a + b) + (b - a) * ((1 + 1) * (a * b)) := by
                rw [mul_one]; congr 1; ac_rfl
          _ = (b - a) * (1 + (a + b) + (1 + 1) * (a * b)) := by
                rw [← OrderedField.left_distrib, ← OrderedField.left_distrib]
          _ = (b - a) * (1 + a + b + (1 + 1) * (a * b)) := by ac_rfl
      exact hfac.symm ▸ rfl
    rw [OrderedField.mul_comm (1 + (1 + 1) * b) ((1 + 1) * a * (1 + a)), hnum_id,
        OrderedField.mul_assoc (1 + 1) (b - a), sub_self]
  rw [hsub]
  have hpos_ba : 0 < b - a := sub_pos_of_lt hab
  have hpos_fac : 0 < 1 + a + b + (1 + 1) * (a * b) := by
    have h1 : 0 < 1 + a := add_pos_of_pos_of_nonneg zero_lt_one ha
    have h2 : 0 ≤ b + (1 + 1) * (a * b) :=
      add_nonneg hb (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (OrderedField.mul_nonneg ha hb))
    rw [OrderedField.add_assoc (1 + a)]
    exact add_pos_of_pos_of_nonneg h1 h2
  have hnum : 0 < (1 + 1) * (b - a) * (1 + a + b + (1 + 1) * (a * b)) :=
    mul_pos (mul_pos zero_lt_two hpos_ba) hpos_fac
  exact div_pos hnum (mul_pos hdb hda)

/-- Concrete `HyperbolicField R` instance over any `OrderedField R` via
    rational hyperbola parameterization `chAlg^2 - shAlg^2 = 1`. -/
@[instance_reducible]
noncomputable def instHyperbolicFieldAlg (R : Type) [OrderedField R] : HyperbolicField R where
  sh := shAlg
  ch := chAlg
  ch_sq_sub_sh_sq := fun x => by
    unfold chAlg shAlg
    have hd : (1 : R) + (1 + 1) * absAlg x ≠ 0 := denAlg_ne_zero x
    have hdd : ((1 : R) + (1 + 1) * absAlg x) * ((1 : R) + (1 + 1) * absAlg x) ≠ 0 := mul_ne_zero hd hd
    rw [div_mul_div_alg hd hd, div_mul_div_alg hd hd, div_sub_div_same_alg]
    let u := absAlg x
    have hu : x * x = u * u := (absAlg_sq x).symm
    have hnum_eq :
        (1 + (1 + 1) * u + (1 + 1) * (x * x)) * (1 + (1 + 1) * u + (1 + 1) * (x * x))
        - ((1 + 1) * x * (1 + u)) * ((1 + 1) * x * (1 + u))
        = (1 + (1 + 1) * u) * (1 + (1 + 1) * u) := by
      have hprod_x : ((1 + 1) * x * (1 + u)) * ((1 + 1) * x * (1 + u))
          = (1 + 1) * (1 + 1) * (u * u) * ((1 + u) * (1 + u)) := by
        calc ((1 + 1) * x * (1 + u)) * ((1 + 1) * x * (1 + u))
            = (1 + 1) * (1 + 1) * (x * x) * ((1 + u) * (1 + u)) := by ac_rfl
          _ = (1 + 1) * (1 + 1) * (u * u) * ((1 + u) * (1 + u)) := by rw [hu]
      rw [hu, hprod_x]
      let A := (1 : R) + (1 + 1) * u
      let B := (1 + 1) * (u * u)
      have e1 : (A + B) * (A + B) = A * A + (1 + 1) * A * B + B * B := by
        calc (A + B) * (A + B)
            = A * A + (A * B + B * A) + B * B := by
                simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
          _ = A * A + (A * B + A * B) + B * B := by rw [OrderedField.mul_comm B A]
          _ = A * A + ((1 + 1) * (A * B)) + B * B := by
                rw [right_distrib (1 : R) 1, OrderedField.one_mul]
          _ = A * A + (1 + 1) * A * B + B * B := by rw [OrderedField.mul_assoc (1 + 1) A B]
      have e2 : (1 + 1) * A * B + B * B
          = (1 + 1) * (1 + 1) * (u * u) * ((1 + u) * (1 + u)) := by
        change (1 + 1) * (1 + (1 + 1) * u) * ((1 + 1) * (u * u))
             + ((1 + 1) * (u * u)) * ((1 + 1) * (u * u))
             = (1 + 1) * (1 + 1) * (u * u) * ((1 + u) * (1 + u))
        have hL : (1 + 1) * (1 + (1 + 1) * u) * ((1 + 1) * (u * u))
                + ((1 + 1) * (u * u)) * ((1 + 1) * (u * u))
            = (1 + 1) * (1 + 1) * (u * u) * ((1 + (1 + 1) * u) + u * u) := by
          have pA : (1 + 1) * (1 + (1 + 1) * u) * ((1 + 1) * (u * u))
              = (1 + 1) * (1 + 1) * (u * u) * (1 + (1 + 1) * u) := by ac_rfl
          have pB : ((1 + 1) * (u * u)) * ((1 + 1) * (u * u))
              = (1 + 1) * (1 + 1) * (u * u) * (u * u) := by ac_rfl
          rw [pA, pB, ← OrderedField.left_distrib]
        have hR : (1 + u) * (1 + u) = 1 + (1 + 1) * u + u * u := by
          calc (1 + u) * (1 + u)
              = 1 + (u + u) + u * u := by
                  simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul, mul_one]; ac_rfl
            _ = 1 + (1 + 1) * u + u * u := by
                  rw [← OrderedField.one_mul u, ← right_distrib]; simp [OrderedField.one_mul]
        rw [hL, hR]
      change (A + B) * (A + B) - (1 + 1) * (1 + 1) * (u * u) * ((1 + u) * (1 + u)) = A * A
      rw [e1, OrderedField.add_assoc (A * A), e2, add_sub_cancel]
    change ((1 + (1 + 1) * u + (1 + 1) * (x * x)) * (1 + (1 + 1) * u + (1 + 1) * (x * x))
         - ((1 + 1) * x * (1 + u)) * ((1 + 1) * x * (1 + u))) / ((1 + (1 + 1) * u) * (1 + (1 + 1) * u)) = 1
    rw [hnum_eq]
    exact div_self hdd
  ch_ge_one := fun x => by
    unfold chAlg
    have hd : (0 : R) < 1 + (1 + 1) * absAlg x := denAlg_pos x
    have hne : (1 : R) + (1 + 1) * absAlg x ≠ 0 := ne_of_gt hd
    have hadd : (1 : R) + ((1 + 1) * (x * x)) / (1 + (1 + 1) * absAlg x)
        = (1 + (1 + 1) * absAlg x + (1 + 1) * (x * x)) / (1 + (1 + 1) * absAlg x) := by
      calc (1 : R) + ((1 + 1) * (x * x)) / (1 + (1 + 1) * absAlg x)
          = (1 + (1 + 1) * absAlg x) / (1 + (1 + 1) * absAlg x)
            + ((1 + 1) * (x * x)) / (1 + (1 + 1) * absAlg x) := by rw [div_self hne]
        _ = (1 + (1 + 1) * absAlg x + (1 + 1) * (x * x)) / (1 + (1 + 1) * absAlg x) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← right_distrib]
    have hnn : (0 : R) ≤ ((1 + 1) * (x * x)) / (1 + (1 + 1) * absAlg x) :=
      OrderedField.mul_nonneg
        (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (sq_nonneg x))
        (le_of_lt (inv_pos hd))
    rw [← hadd]
    have h1 := add_le_add_right hnn 1
    rwa [OrderedField.zero_add, OrderedField.add_comm _ 1] at h1
  sh_zero := by
    unfold shAlg
    rw [absAlg_of_nonneg (OrderedField.le_refl 0), mul_zero, zero_mul, zero_div_alg]
  ch_zero := by
    unfold chAlg
    rw [absAlg_of_nonneg (OrderedField.le_refl 0), mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    exact div_self (ne_of_gt zero_lt_one)
  sh_pos := fun x hx => by
    unfold shAlg
    rw [absAlg_of_nonneg (le_of_lt hx)]
    have hnum : (0 : R) < (1 + 1) * x * (1 + x) :=
      mul_pos (mul_pos zero_lt_two hx) (add_pos zero_lt_one hx)
    have hden : (0 : R) < 1 + (1 + 1) * x := by
      rw [← absAlg_of_nonneg (le_of_lt hx)]; exact denAlg_pos x
    exact div_pos hnum hden
  sh_strictMono := fun a b hab => by
    rcases OrderedField.le_total 0 a with ha | ha
    · exact shAlg_strictMono_nonneg ha hab
    · rcases OrderedField.le_total 0 b with hb | hb
      · by_cases ha0 : a = 0
        · rw [ha0]; exact shAlg_strictMono_nonneg (OrderedField.le_refl 0) (ha0 ▸ hab)
        · have han : a < 0 := (OrderedField.lt_iff_le_not_le _ _).mpr
            ⟨ha, fun h0a => ha0 (OrderedField.le_antisymm ha h0a)⟩
          have hna : 0 < -a := neg_pos_of_neg han
          have hsha : shAlg a < 0 := by
            have hp : 0 < shAlg (-a) := by
              have hd := shAlg_strictMono_nonneg (OrderedField.le_refl 0) hna
              unfold shAlg at hd
              rw [absAlg_of_nonneg (OrderedField.le_refl 0), mul_zero, zero_mul, zero_div_alg] at hd
              exact hd
            have := neg_neg_of_pos hp
            rwa [shAlg_neg, neg_neg] at this
          have hshb : 0 ≤ shAlg b := by
            by_cases hb0 : b = 0
            · rw [hb0]; unfold shAlg
              rw [absAlg_of_nonneg (OrderedField.le_refl 0), mul_zero, zero_mul, zero_div_alg]
              exact OrderedField.le_refl 0
            · have hbp : 0 < b := (OrderedField.lt_iff_le_not_le _ _).mpr
                ⟨hb, fun hb0' => hb0 (OrderedField.le_antisymm hb0' hb)⟩
              exact le_of_lt (by
                unfold shAlg; rw [absAlg_of_nonneg hb]
                exact div_pos (mul_pos (mul_pos zero_lt_two hbp) (add_pos zero_lt_one hbp))
                  (by rw [← absAlg_of_nonneg hb]; exact denAlg_pos b))
          exact lt_of_lt_of_le hsha hshb
      · have hnb : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
        have hlt : -b < -a := neg_lt_neg hab
        have hmono := shAlg_strictMono_nonneg hnb hlt
        rw [shAlg_neg, shAlg_neg] at hmono
        have hres := neg_lt_neg hmono
        rwa [neg_neg, neg_neg] at hres

private theorem sq_eq_zero_alg {a : R} (h : a * a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · exact absurd h (mul_ne_zero ha ha)

private theorem normSqAlg_pos {u : R × R} (hnz : u ≠ ((0 : R), (0 : R))) :
    (0 : R) < u.1 * u.1 + u.2 * u.2 := by
  apply lt_of_not_le
  intro hle
  have h1le : u.1 * u.1 ≤ 0 := by
    have h := OrderedField.add_le_add_left 0 (u.2 * u.2) (u.1 * u.1) (sq_nonneg u.2)
    rw [add_zero] at h
    exact OrderedField.le_trans h hle
  have h2le : u.2 * u.2 ≤ 0 := by
    have h := add_le_add_right (sq_nonneg u.1) (u.2 * u.2)
    rw [OrderedField.zero_add] at h
    exact OrderedField.le_trans h hle
  have hu1 : u.1 = 0 := sq_eq_zero_alg (OrderedField.le_antisymm h1le (sq_nonneg u.1))
  have hu2 : u.2 = 0 := sq_eq_zero_alg (OrderedField.le_antisymm h2le (sq_nonneg u.2))
  exact hnz (Prod.ext hu1 hu2)

/-- Concrete 2D `@SpectralModel R (instHyperbolicFieldAlg R)` over any `OrderedField R`. -/
noncomputable def toySpectralModelAlg (R : Type) [OrderedField R] :
    @SpectralModel R (instHyperbolicFieldAlg R) :=
  letI := instHyperbolicFieldAlg R
  { Fn := R × R
    zeroFn := ((0 : R), (0 : R))
    addFn := fun u v => (u.1 + v.1, u.2 + v.2)
    smulFn := fun c u => (c * u.1, c * u.2)
    sechFn := ((1 : R), (0 : R))
    sech_ne_zero := fun h => OrderedField.zero_ne_one (congrArg Prod.fst h).symm
    normSq := fun u => u.1 * u.1 + u.2 * u.2
    normSq_nonneg := fun u => add_nonneg (sq_nonneg u.1) (sq_nonneg u.2)
    normSq_pos := fun {u} hnz => normSqAlg_pos hnz
    inner := fun u v => u.1 * v.1 + u.2 * v.2
    kinSq := fun u => two * (u.2 * u.2)
    kinSq_nonneg := fun u => OrderedField.mul_nonneg (le_of_lt two_pos) (sq_nonneg u.2)
    Admissible := fun _ => True
    admissible_sech2 := trivial
    admissible_Q1 := fun _ _ => trivial
    admissible_V1 := fun _ _ => trivial
    potForm := fun V u => V 0 * (u.1 * u.1 + u.2 * u.2)
    potForm_lt := fun {V₁ V₂ u} _ _ hnz hlt =>
      mul_lt_mul_of_pos_right (hlt 0) (normSqAlg_pos hnz)
    pt_orth_nonneg := fun {u} _ horth => by
      have hu1 : u.1 = 0 := by
        change u.1 * 1 + u.2 * 0 = 0 at horth
        rwa [mul_one, mul_zero, add_zero] at horth
      have hsech0 : sech2 (R := R) 0 = 1 := by
        unfold sech2
        change 1 / (chAlg 0 * chAlg 0) = 1
        have hc0 : chAlg (0 : R) = 1 := (instHyperbolicFieldAlg R).ch_zero
        rw [hc0, mul_one]
        exact div_self (ne_of_gt zero_lt_one)
      change 0 ≤ two * (u.2 * u.2) + -(two * sech2 (R := R) 0) * (u.1 * u.1 + u.2 * u.2)
      rw [hu1, zero_mul, OrderedField.zero_add, hsech0, mul_one, neg_mul, add_right_neg]
      exact OrderedField.le_refl 0
    lin_indep_orth_sech := fun f₁ f₂ hf₁ _ hli => by
      by_cases h1 : f₁.1 = 0
      · refine ⟨1, 0, Or.inl (ne_of_gt zero_lt_one), ?_, ?_⟩
        · have hsimp : (1 * f₁.1 + 0 * f₂.1, 1 * f₁.2 + 0 * f₂.2) = f₁ := by
            rw [OrderedField.one_mul, OrderedField.one_mul, zero_mul, zero_mul, add_zero, add_zero]
          simpa [hsimp] using hf₁
        · change (1 * f₁.1 + 0 * f₂.1) * 1 + (1 * f₁.2 + 0 * f₂.2) * 0 = 0
          rw [h1, mul_zero, zero_mul, add_zero, zero_mul, mul_zero, add_zero]
      · refine ⟨f₂.1, -f₁.1, Or.inr (fun hn => h1 (by
          have hnn := congrArg (- ·) hn
          rw [neg_neg] at hnn
          have hz : -(0 : R) = (0 : R) := neg_zero
          exact hnn.trans hz)), ?_, ?_⟩
        · intro heq
          have hc := hli f₂.1 (-f₁.1) heq
          have hnn := congrArg (- ·) hc.2
          rw [neg_neg] at hnn
          have hz : -(0 : R) = (0 : R) := neg_zero
          exact h1 (hnn.trans hz)
        · change (f₂.1 * f₁.1 + (-f₁.1) * f₂.1) * 1 + (f₂.1 * f₁.2 + (-f₁.1) * f₂.2) * 0 = 0
          rw [mul_zero, add_zero, mul_one, neg_mul, OrderedField.mul_comm f₂.1 f₁.1, add_right_neg]
    omega2 := fun r => V_1 r 0
    groundState := fun _ => ((1 : R), (0 : R))
    groundState_ne_zero := fun _ _ h => OrderedField.zero_ne_one (congrArg Prod.fst h).symm
    groundState_rayleigh := fun r _ => by
      change two * (0 * 0) + V_1 r 0 * (1 * 1 + 0 * 0) = V_1 r 0 * (1 * 1 + 0 * 0)
      rw [mul_zero, mul_zero, OrderedField.zero_add]
    rayleigh_min := fun r _ u => by
      change V_1 r 0 * (u.1 * u.1 + u.2 * u.2) ≤ two * (u.2 * u.2) + V_1 r 0 * (u.1 * u.1 + u.2 * u.2)
      have hnn : 0 ≤ two * (u.2 * u.2) :=
        OrderedField.mul_nonneg (le_of_lt two_pos) (sq_nonneg u.2)
      have h := add_le_add_right hnn (V_1 r 0 * (u.1 * u.1 + u.2 * u.2))
      rwa [OrderedField.zero_add] at h }

end AlgebraicModel

/-- Concrete `HyperbolicField ExactRat.Q` and `SpectralModel ExactRat.Q` instances. -/
@[instance_reducible]
noncomputable def instHyperbolicFieldQ : HyperbolicField Q := instHyperbolicFieldAlg Q
noncomputable def toySpectralModelQ : @SpectralModel Q instHyperbolicFieldQ := toySpectralModelAlg Q

/-- Concrete non-vacuity proof: `HyperbolicField ExactRat.Q` and `SpectralModel ExactRat.Q`
    are jointly inhabited with zero unproved axioms. -/
theorem hyperbolic_spectral_model_nonempty :
    Nonempty (Σ (hH : HyperbolicField Q), @SpectralModel Q hH) :=
  ⟨⟨instHyperbolicFieldQ, toySpectralModelQ⟩⟩

/-! ### Minimal Field Extension `QSqrt2 = Q(sqrt 2)` and Zero-Energy Crossing Witness

In `ExactRat.Q`, `toySpectralModelQ.omega2 r = (1 - shAlg r^2) / (1 + shAlg r^2)` can never
equal `0` (as proved below in `Q_toySpectralModel_omega2_ne_zero`), because `shAlg r^2 = 1`
requires `chAlg r^2 = 2`. Extending `ExactRat.Q` to `QSqrt2 = Q(sqrt 2)` supplies a genuine
ordered field containing `sqrt 2` where `HyperbolicField QSqrt2` and `SpectralModel QSqrt2`
are jointly inhabited AND `toySpectralModelQSqrt2.omega2 (1/sqrt 2) = 0` is realized. -/

private theorem nat_sq_eq_two_mul_sq_false (u v : Nat) (hv : 0 < v) (h : u * u = 2 * (v * v)) :
    False := by
  induction u using Nat.strongRecOn generalizing v with
  | ind u ih =>
    have hu_even : u % 2 = 0 := by
      by_cases hmod : u % 2 = 0
      · exact hmod
      · have hmod1 : u = 2 * (u / 2) + 1 := by omega
        let k := u / 2
        have hk2 : (2 * k) * (2 * k) = 4 * (k * k) := by
          calc (2 * k) * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
            _ = 4 * (k * k) := rfl
        have hsq : u * u = 2 * (2 * (k * k) + 2 * k) + 1 := by
          calc u * u = (2 * k + 1) * (2 * k + 1) := by rw [← hmod1]
            _ = (2 * k) * (2 * k) + 2 * k + 2 * k + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            _ = 4 * (k * k) + 4 * k + 1 := by rw [hk2]; omega
            _ = 2 * (2 * (k * k) + 2 * k) + 1 := by omega
        omega
    let u' := u / 2
    have hu' : u = 2 * u' := by omega
    have hv_eq : v * v = 2 * (u' * u') := by
      have h1 : (2 * u') * (2 * u') = 4 * (u' * u') := by
        calc (2 * u') * (2 * u') = (2 * 2) * (u' * u') := by ac_rfl
          _ = 4 * (u' * u') := rfl
      rw [hu', h1] at h
      omega
    have hv_even : v % 2 = 0 := by
      by_cases hmod : v % 2 = 0
      · exact hmod
      · have hmod1 : v = 2 * (v / 2) + 1 := by omega
        let m := v / 2
        have hm2 : (2 * m) * (2 * m) = 4 * (m * m) := by
          calc (2 * m) * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
            _ = 4 * (m * m) := rfl
        have hsq : v * v = 2 * (2 * (m * m) + 2 * m) + 1 := by
          calc v * v = (2 * m + 1) * (2 * m + 1) := by rw [← hmod1]
            _ = (2 * m) * (2 * m) + 2 * m + 2 * m + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            _ = 4 * (m * m) + 4 * m + 1 := by rw [hm2]; omega
            _ = 2 * (2 * (m * m) + 2 * m) + 1 := by omega
        omega
    let v' := v / 2
    have hv' : v = 2 * v' := by omega
    have hu_eq2 : u' * u' = 2 * (v' * v') := by
      have h1 : (2 * v') * (2 * v') = 4 * (v' * v') := by
        calc (2 * v') * (2 * v') = (2 * 2) * (v' * v') := by ac_rfl
          _ = 4 * (v' * v') := rfl
      rw [hv', h1] at hv_eq
      omega
    have hu_pos : 0 < u := by
      by_cases hu0 : u = 0
      · rw [hu0] at h
        have hv0 : v * v = 0 := by omega
        rcases Nat.mul_eq_zero.mp hv0 with hz | hz <;> omega
      · omega
    have hu'_lt : u' < u := by omega
    have hv'_pos : 0 < v' := by omega
    exact ih u' hu'_lt v' hv'_pos hu_eq2

private theorem two_mul_sq_ne_sq_Q {a b : Q} (hb : b ≠ 0) :
    a * a ≠ ((1 : Q) + 1) * (b * b) := by
  intro h
  rcases Quotient.exists_rep a with ⟨ra, hra⟩
  rcases Quotient.exists_rep b with ⟨rb, hrb⟩
  rw [← hra] at h
  rw [← hrb] at h hb
  have hbnz : rb.num ≠ 0 := by
    intro hz
    apply hb
    apply Quotient.sound
    change eqv rb ⟨0, 1, by omega⟩
    unfold eqv; dsimp; rw [hz]; simp
  have h2q : ((1 : Q) + 1) = Quotient.mk instSetoid ⟨2, 1, by omega⟩ :=
    Quotient.sound rfl
  rw [h2q] at h
  have heq : eqv ⟨ra.num * ra.num, ra.den * ra.den, Int.mul_pos ra.den_pos ra.den_pos⟩
                 ⟨2 * (rb.num * rb.num), 1 * (rb.den * rb.den), Int.mul_pos (by omega) (Int.mul_pos rb.den_pos rb.den_pos)⟩ :=
    Quotient.exact h
  unfold eqv at heq; dsimp at heq
  have hid : (ra.num * rb.den) * (ra.num * rb.den) = 2 * ((rb.num * ra.den) * (rb.num * ra.den)) := by
    have e1 : (ra.num * rb.den) * (ra.num * rb.den) = (ra.num * ra.num) * (rb.den * rb.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : 2 * ((rb.num * ra.den) * (rb.num * ra.den)) = (2 * (rb.num * rb.num)) * (ra.den * ra.den) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have heq' : (ra.num * ra.num) * (rb.den * rb.den) = (2 * (rb.num * rb.num)) * (ra.den * ra.den) := by
      simpa [Int.one_mul] using heq
    rw [e1, e2, heq']
  have hnat : (ra.num * rb.den).natAbs * (ra.num * rb.den).natAbs =
              2 * ((rb.num * ra.den).natAbs * (rb.num * ra.den).natAbs) := by
    have h1 := congrArg Int.natAbs hid
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
    simpa [Int.natAbs_mul] using h1
  have hv_pos : 0 < (rb.num * ra.den).natAbs := by
    apply Int.natAbs_pos.mpr
    exact Int.mul_ne_zero hbnz (Int.ne_of_gt ra.den_pos)
  exact nat_sq_eq_two_mul_sq_false _ _ hv_pos hnat

/-- In `ExactRat.Q`, `toySpectralModelQ.omega2 r` can never vanish (`omega2 r ≠ 0`),
    confirming `ExactRat.Q` cannot realize `omega2_ivt` across `0`. -/
theorem Q_toySpectralModel_omega2_ne_zero (r : Q) :
    @SpectralModel.omega2 Q instHyperbolicFieldQ toySpectralModelQ r ≠ 0 := by
  letI : HyperbolicField Q := instHyperbolicFieldQ
  intro hz
  change @V_1 Q instHyperbolicFieldQ r 0 = 0 at hz
  unfold V_1 Q_1 at hz
  have hC : C (R := Q) 0 = 1 := by
    unfold C
    change chAlg (0 : Q) * chAlg (0 : Q) = 1
    have hc0 : chAlg (0 : Q) = 1 := instHyperbolicFieldQ.ch_zero
    rw [hc0, mul_one]
  rw [hC, OrderedField.one_mul] at hz
  have hne : S (R := Q) r + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (shAlg r)) zero_lt_one)
  have hsub : 1 + -(two * S (R := Q) r) / (S (R := Q) r + 1) = (1 - S (R := Q) r) / (S (R := Q) r + 1) := by
    calc 1 + -(two * S (R := Q) r) / (S (R := Q) r + 1)
        = (S (R := Q) r + 1) / (S (R := Q) r + 1) + -(two * S (R := Q) r) / (S (R := Q) r + 1) := by rw [div_self hne]
      _ = ((S (R := Q) r + 1) + -(two * S (R := Q) r)) / (S (R := Q) r + 1) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← right_distrib]
      _ = (1 - S (R := Q) r) / (S (R := Q) r + 1) := by
          congr 1; unfold two
          rw [right_distrib (1 : Q) 1, OrderedField.one_mul, neg_add, OrderedField.add_comm (S (R := Q) r) 1,
              OrderedField.add_assoc, ← OrderedField.add_assoc (S (R := Q) r), add_right_neg, OrderedField.zero_add]
          rfl
  rw [hsub] at hz
  have hnum : 1 - S (R := Q) r = 0 := by
    have := congrArg (· * (S (R := Q) r + 1)) hz
    rwa [div_mul_cancel hne, zero_mul] at this
  have hSeq : shAlg r * shAlg r = 1 := (eq_of_sub_eq_zero_alg hnum).symm
  have hch_sq : chAlg r * chAlg r = (1 : Q) + 1 := by
    have hch := instHyperbolicFieldQ.ch_sq_sub_sh_sq r
    change chAlg r * chAlg r - shAlg r * shAlg r = 1 at hch
    rw [hSeq] at hch
    have h1 := congrArg (· + 1) hch
    rwa [sub_add_cancel] at h1
  exact (two_mul_sq_ne_sq_Q (a := chAlg r) (b := 1) (ne_of_gt zero_lt_one)) (by
    simpa [mul_one] using hch_sq)

/-- Quadratic field extension `QSqrt2 = Q(sqrt 2)` represented as `(a, b)` for `a + b * sqrt(2)`. -/
@[ext]
structure QSqrt2 where
  a : Q
  b : Q

private def twoQ : Q := (1 : Q) + 1

private def normQS2 (x : QSqrt2) : Q := x.a * x.a - twoQ * (x.b * x.b)

private theorem normQS2_eq_zero_iff (x : QSqrt2) :
    normQS2 x = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  · intro h
    unfold normQS2 twoQ at h
    by_cases hb : x.b = 0
    · rw [hb, zero_mul, mul_zero, sub_eq_add_neg, neg_zero, add_zero] at h
      have ha : x.a = 0 := sq_eq_zero_alg h
      exact QSqrt2.ext ha hb
    · have haa : x.a * x.a = ((1 : Q) + 1) * (x.b * x.b) := (eq_of_sub_eq_zero_alg h)
      exact absurd haa (two_mul_sq_ne_sq_Q hb)
  · intro h; subst h; unfold normQS2; rw [zero_mul, mul_zero, sub_self]

instance : Zero QSqrt2 := ⟨⟨0, 0⟩⟩
instance : One QSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg QSqrt2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul QSqrt2 := ⟨fun x y => ⟨x.a * y.a + twoQ * (x.b * y.b), x.a * y.b + x.b * y.a⟩⟩

private noncomputable def invQS2 (x : QSqrt2) : QSqrt2 :=
  letI := Classical.propDecidable
  let d := normQS2 x
  if d = 0 then ⟨0, 0⟩ else ⟨x.a / d, (-x.b) / d⟩

private def nonnegQS2 (x : QSqrt2) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ twoQ * (x.b * x.b) ≤ x.a * x.a) ∨
  (x.a < 0 ∧ 0 ≤ x.b ∧ x.a * x.a ≤ twoQ * (x.b * x.b))

private theorem nonnegQS2_zero : nonnegQS2 (0 : QSqrt2) :=
  Or.inl ⟨OrderedField.le_refl 0, OrderedField.le_refl 0⟩

private theorem nonnegQS2_neg_both {x : QSqrt2} (hx : nonnegQS2 x) (hnx : nonnegQS2 (-x)) :
    x = 0 := by
  change nonnegQS2 ⟨-x.a, -x.b⟩ at hnx
  have hab : x.a = 0 ∧ x.b = 0 := by
    rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, h1⟩ | ⟨ha, hb, h1⟩
    · rcases hnx with ⟨hna, hnb⟩ | ⟨hna, hnb, h2⟩ | ⟨hna, _, _⟩
      · exact ⟨OrderedField.le_antisymm (by have := neg_le_neg hna; rwa [neg_neg, neg_zero] at this) ha,
               OrderedField.le_antisymm (by have := neg_le_neg hnb; rwa [neg_neg, neg_zero] at this) hb⟩
      · have ha0 : x.a = 0 := OrderedField.le_antisymm (by have := neg_le_neg hna; rwa [neg_neg, neg_zero] at this) ha
        have hb0 : x.b = 0 := by
          have hb_pos : 0 < x.b := by
            have := neg_lt_neg hnb
            rwa [neg_neg, neg_zero] at this
          rw [neg_mul_neg, neg_mul_neg, ha0, zero_mul] at h2
          have hp : 0 < twoQ * (x.b * x.b) := mul_pos zero_lt_two (mul_pos hb_pos hb_pos)
          exact absurd h2 (not_le_of_gt hp)
        exact ⟨ha0, hb0⟩
      · have hb0 : x.b = 0 := OrderedField.le_antisymm (by have := neg_le_neg (by assumption : 0 ≤ -x.b); rwa [neg_neg, neg_zero] at this) hb
        have ha0 : x.a = 0 := by
          have h2 : (-x.a) * (-x.a) ≤ twoQ * ((-x.b) * (-x.b)) := by assumption
          rw [neg_mul_neg, neg_mul_neg, hb0, zero_mul, mul_zero] at h2
          have hsq0 : x.a * x.a = 0 := OrderedField.le_antisymm h2 (sq_nonneg x.a)
          exact sq_eq_zero_alg hsq0
        exact ⟨ha0, hb0⟩
    · rcases hnx with ⟨hna, _⟩ | ⟨_, hnb, _⟩ | ⟨_, _, h2⟩
      · exact absurd (by have := neg_le_neg hna; rwa [neg_neg, neg_zero] at this) (not_le_of_gt (lt_of_not_le (fun hle => by
          have ha0 : x.a = 0 := OrderedField.le_antisymm hle ha
          rw [ha0, zero_mul] at h1
          have hp : 0 < twoQ * (x.b * x.b) := mul_pos zero_lt_two (by
            have hnb' : 0 < -x.b := neg_pos_of_neg hb
            have := mul_pos hnb' hnb'; rwa [neg_mul_neg] at this)
          exact not_le_of_gt hp h1)))
      · have hxp : 0 < x.b := by have := neg_lt_neg hnb; rwa [neg_neg, neg_zero] at this
        exact absurd (lt_trans hb hxp) (lt_irrefl _)
      · have h2' : x.a * x.a ≤ twoQ * (x.b * x.b) := by rwa [neg_mul_neg, neg_mul_neg] at h2
        have hnorm : normQS2 x = 0 := by
          unfold normQS2
          have heq := OrderedField.le_antisymm h2' h1
          rw [heq, sub_self]
        have hx0 := (normQS2_eq_zero_iff x).mp hnorm
        exact ⟨congrArg QSqrt2.a hx0, congrArg QSqrt2.b hx0⟩
    · rcases hnx with ⟨_, hnb⟩ | ⟨_, _, h2⟩ | ⟨hna, _, _⟩
      · have hb0 : x.b = 0 := OrderedField.le_antisymm (by have := neg_le_neg hnb; rwa [neg_neg, neg_zero] at this) hb
        rw [hb0, zero_mul, mul_zero] at h1
        exact absurd (lt_of_lt_of_le (by have := neg_pos_of_neg ha; have p := mul_pos this this; rwa [neg_mul_neg] at p) h1) (lt_irrefl (0 : Q))
      · have h2' : twoQ * (x.b * x.b) ≤ x.a * x.a := by rwa [neg_mul_neg, neg_mul_neg] at h2
        have hnorm : normQS2 x = 0 := by
          unfold normQS2
          have heq := OrderedField.le_antisymm h1 h2'
          rw [heq, sub_self]
        have hx0 := (normQS2_eq_zero_iff x).mp hnorm
        exact ⟨congrArg QSqrt2.a hx0, congrArg QSqrt2.b hx0⟩
      · have hna' : 0 < x.a := by have := neg_lt_neg hna; rwa [neg_neg, neg_zero] at this
        exact absurd (lt_trans ha hna') (lt_irrefl _)
  exact QSqrt2.ext hab.1 hab.2

private theorem add_neg_Q {a b : Q} (ha : a < 0) (hb : b < 0) : a + b < 0 := by
  have h := add_lt_add_left hb a
  rw [add_zero] at h
  exact lt_trans h ha

private theorem nonnegQS2_total (x : QSqrt2) : nonnegQS2 x ∨ nonnegQS2 (-x) := by
  change nonnegQS2 x ∨ nonnegQS2 ⟨-x.a, -x.b⟩
  by_cases ha : (0 : Q) ≤ x.a
  · by_cases hb : (0 : Q) ≤ x.b
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · have hbn : x.b < 0 := lt_of_not_le hb
      rcases OrderedField.le_total (twoQ * (x.b * x.b)) (x.a * x.a) with h | h
      · exact Or.inl (Or.inr (Or.inl ⟨ha, hbn, h⟩))
      · by_cases ha0 : x.a = 0
        · exact Or.inr (Or.inl ⟨by rw [ha0, neg_zero]; exact OrderedField.le_refl 0,
                                le_of_lt (neg_pos_of_neg hbn)⟩)
        · have hap : 0 < x.a := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨ha, fun h0 => ha0 (OrderedField.le_antisymm h0 ha)⟩
          exact Or.inr (Or.inr (Or.inr ⟨neg_neg_of_pos hap, le_of_lt (neg_pos_of_neg hbn), by
            rwa [neg_mul_neg, neg_mul_neg]⟩))
  · have han : x.a < 0 := lt_of_not_le ha
    by_cases hb : (0 : Q) ≤ x.b
    · rcases OrderedField.le_total (x.a * x.a) (twoQ * (x.b * x.b)) with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨han, hb, h⟩))
      · by_cases hb0 : x.b = 0
        · exact Or.inr (Or.inl ⟨le_of_lt (neg_pos_of_neg han),
                                by rw [hb0, neg_zero]; exact OrderedField.le_refl 0⟩)
        · have hbp : 0 < x.b := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hb, fun h0 => hb0 (OrderedField.le_antisymm h0 hb)⟩
          exact Or.inr (Or.inr (Or.inl ⟨le_of_lt (neg_pos_of_neg han), neg_neg_of_pos hbp, by
            rwa [neg_mul_neg, neg_mul_neg]⟩))
    · have hbn : x.b < 0 := lt_of_not_le hb
      exact Or.inr (Or.inl ⟨le_of_lt (neg_pos_of_neg han), le_of_lt (neg_pos_of_neg hbn)⟩)

private theorem sq_lt_sq_of_pos {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) (h : a * a < b * b) : a < b := by
  apply lt_of_not_le
  intro hba
  have h1 := mul_le_mul_of_nonneg_left hba (le_of_lt hb)
  have h2 := mul_le_mul_of_nonneg_left hba ha
  rw [OrderedField.mul_comm b a] at h1
  exact not_le_of_gt h (OrderedField.le_trans h1 h2)

private theorem sq_le_sq_of_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases OrderedField.le_total a b with hab | hba
  · exact hab
  · by_cases heq : b = a
    · rw [heq]; exact OrderedField.le_refl a
    · have hlt : b < a := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hba, fun h1 => heq (OrderedField.le_antisymm hba h1)⟩
      have hsq : b * b < a * a := by
        have h1 : b * b ≤ b * a := mul_le_mul_of_nonneg_left (le_of_lt hlt) hb
        have h2 : b * a < a * a := mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt hb hlt)
        exact lt_of_le_of_lt h1 h2
      exact absurd h (not_le_of_gt hsq)
  where
    _unused := ha

private theorem two_mul_sq_lt_sq_of {a b : Q} (hb : b ≠ 0) (h : twoQ * (b * b) ≤ a * a) :
    twoQ * (b * b) < a * a := by
  have hne : a * a ≠ twoQ * (b * b) := two_mul_sq_ne_sq_Q hb
  exact (OrderedField.lt_iff_le_not_le _ _).mpr ⟨h, fun h2 => hne (OrderedField.le_antisymm h2 h)⟩

private theorem sq_lt_two_mul_sq_of {a b : Q} (ha : a ≠ 0) (h : a * a ≤ twoQ * (b * b)) :
    a * a < twoQ * (b * b) := by
  by_cases hb : b = 0
  · rw [hb, zero_mul, mul_zero] at h
    have hp : 0 < a * a := by
      rcases OrderedField.le_total 0 a with ha0 | ha0
      · have hap : 0 < a := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨ha0, fun h1 => ha (OrderedField.le_antisymm h1 ha0)⟩
        exact mul_pos hap hap
      · have han : a < 0 := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨ha0, fun h1 => ha (OrderedField.le_antisymm ha0 h1)⟩
        have hnap : 0 < -a := neg_pos_of_neg han
        have := mul_pos hnap hnap; rwa [neg_mul_neg] at this
    exact absurd h (not_le_of_gt hp)
  · have hne : a * a ≠ twoQ * (b * b) := two_mul_sq_ne_sq_Q hb
    exact (OrderedField.lt_iff_le_not_le _ _).mpr ⟨h, fun h2 => hne (OrderedField.le_antisymm h h2)⟩

private theorem pos_a_of_neg_b {a b : Q} (ha : 0 ≤ a) (hb : b < 0) (h : twoQ * (b * b) ≤ a * a) :
    0 < a := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul] at h
    have hnb : 0 < -b := neg_pos_of_neg hb
    have hp : 0 < twoQ * (b * b) := mul_pos zero_lt_two (by have := mul_pos hnb hnb; rwa [neg_mul_neg] at this)
    exact absurd h (not_le_of_gt hp)
  · exact (OrderedField.lt_iff_le_not_le _ _).mpr ⟨ha, fun h0 => ha0 (OrderedField.le_antisymm h0 ha)⟩

private theorem pos_d_of_neg_c {c d : Q} (hc : c < 0) (hd : 0 ≤ d) (h : c * c ≤ twoQ * (d * d)) :
    0 < d := by
  by_cases hd0 : d = 0
  · rw [hd0, zero_mul, mul_zero] at h
    have hnc : 0 < -c := neg_pos_of_neg hc
    have hp : 0 < c * c := by have := mul_pos hnc hnc; rwa [neg_mul_neg] at this
    exact absurd h (not_le_of_gt hp)
  · exact (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hd, fun h0 => hd0 (OrderedField.le_antisymm h0 hd)⟩

private theorem opp_cross_lt {a b c d : Q} (ha : 0 ≤ a) (hb : b < 0) (h1 : twoQ * (b * b) ≤ a * a)
    (hc : c < 0) (hd : 0 ≤ d) (h2 : c * c ≤ twoQ * (d * d)) : b * c < a * d := by
  have hap : 0 < a := pos_a_of_neg_b ha hb h1
  have hdp : 0 < d := pos_d_of_neg_c hc hd h2
  have h1' : twoQ * (b * b) < a * a := two_mul_sq_lt_sq_of (ne_of_lt hb) h1
  have h2' : c * c < twoQ * (d * d) := sq_lt_two_mul_sq_of (ne_of_lt hc) h2
  have hmul : (twoQ * (b * b)) * (c * c) < (a * a) * (twoQ * (d * d)) := by
    have hcc : 0 < c * c := by have := neg_pos_of_neg hc; have p := mul_pos this this; rwa [neg_mul_neg] at p
    have h2dd : 0 < twoQ * (d * d) := mul_pos zero_lt_two (mul_pos hdp hdp)
    exact lt_trans (mul_lt_mul_of_pos_right h1' hcc) (mul_lt_mul_of_pos_left h2' (mul_pos hap hap))
  have hbc_sq : (twoQ * (b * b)) * (c * c) = twoQ * ((b * c) * (b * c)) := by ac_rfl
  have had_sq : (a * a) * (twoQ * (d * d)) = twoQ * ((a * d) * (a * d)) := by ac_rfl
  rw [hbc_sq, had_sq] at hmul
  have hsq : (b * c) * (b * c) < (a * d) * (a * d) := by
    have h2q_pos : (0 : Q) < twoQ := zero_lt_two
    have ht := mul_lt_mul_of_pos_left hmul (inv_pos h2q_pos)
    have eL : OrderedField.inv twoQ * (twoQ * ((b * c) * (b * c))) = (b * c) * (b * c) := by
      rw [← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h2q_pos), OrderedField.one_mul]
    have eR : OrderedField.inv twoQ * (twoQ * ((a * d) * (a * d))) = (a * d) * (a * d) := by
      rw [← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h2q_pos), OrderedField.one_mul]
    rwa [eL, eR] at ht
  have hbc_pos : 0 < b * c := by
    have := mul_pos (neg_pos_of_neg hb) (neg_pos_of_neg hc); rwa [neg_mul_neg] at this
  exact sq_lt_sq_of_pos (le_of_lt hbc_pos) (mul_pos hap hdp) hsq

private theorem add_opp_nonneg {a b c d : Q} (ha : 0 ≤ a) (hb : b < 0) (h1 : twoQ * (b * b) ≤ a * a)
    (hc : c < 0) (hd : 0 ≤ d) (h2 : c * c ≤ twoQ * (d * d)) :
    nonnegQS2 ⟨a + c, b + d⟩ := by
  have hap : 0 < a := pos_a_of_neg_b ha hb h1
  have hdp : 0 < d := pos_d_of_neg_c hc hd h2
  have hcross : b * c < a * d := opp_cross_lt ha hb h1 hc hd h2
  by_cases hac : (0 : Q) ≤ a + c
  · by_cases hbd : (0 : Q) ≤ b + d
    · exact Or.inl ⟨hac, hbd⟩
    · have hbd_neg : b + d < 0 := lt_of_not_le hbd
      refine Or.inr (Or.inl ⟨hac, hbd_neg, ?_⟩)
      have hlin : a * (-(b + d)) < (-b) * (a + c) := by
        apply lt_of_sub_pos
        have eq : (-b) * (a + c) - a * (-(b + d)) = a * d - b * c := by
          simp only [sub_eq_add_neg, OrderedField.left_distrib, neg_add, neg_mul, mul_neg, neg_neg]
          rw [OrderedField.mul_comm b a]
          calc -(a * b) + -(b * c) + (a * b + a * d)
              = (-(a * b) + a * b) + (a * d + -(b * c)) := by ac_rfl
            _ = 0 + (a * d + -(b * c)) := by rw [OrderedField.add_left_neg]
            _ = a * d + -(b * c) := OrderedField.zero_add _
        rw [eq]; exact sub_pos_of_lt hcross
      have hL_nn : 0 ≤ a * (-(b + d)) := OrderedField.mul_nonneg ha (le_of_lt (neg_pos_of_neg hbd_neg))
      have hR_pos : 0 < (-b) * (a + c) := lt_of_le_of_lt hL_nn hlin
      have hsq : (a * (-(b + d))) * (a * (-(b + d))) < ((-b) * (a + c)) * ((-b) * (a + c)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hlin) hL_nn) (mul_lt_mul_of_pos_right hlin hR_pos)
      have hsq2 : (a * a) * (twoQ * ((b + d) * (b + d))) < (twoQ * (b * b)) * ((a + c) * (a + c)) := by
        have e1 : (a * a) * (twoQ * ((b + d) * (b + d))) = twoQ * ((a * (-(b + d))) * (a * (-(b + d)))) := by
          have hs : (-(b + d)) * (-(b + d)) = (b + d) * (b + d) := neg_mul_neg _ _
          calc (a * a) * (twoQ * ((b + d) * (b + d))) = (a * a) * (twoQ * ((-(b + d)) * (-(b + d)))) := by rw [hs]
            _ = twoQ * ((a * (-(b + d))) * (a * (-(b + d)))) := by ac_rfl
        have e2 : (twoQ * (b * b)) * ((a + c) * (a + c)) = twoQ * (((-b) * (a + c)) * ((-b) * (a + c))) := by
          have hs : (-b) * (-b) = b * b := neg_mul_neg _ _
          calc (twoQ * (b * b)) * ((a + c) * (a + c)) = (twoQ * ((-b) * (-b))) * ((a + c) * (a + c)) := by rw [hs]
            _ = twoQ * (((-b) * (a + c)) * ((-b) * (a + c))) := by ac_rfl
        rw [e1, e2]
        exact mul_lt_mul_of_pos_left hsq zero_lt_two
      have hsq3 : (twoQ * (b * b)) * ((a + c) * (a + c)) ≤ (a * a) * ((a + c) * (a + c)) := by
        rw [OrderedField.mul_comm (twoQ * (b * b)) ((a + c) * (a + c)),
            OrderedField.mul_comm (a * a) ((a + c) * (a + c))]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg (a + c))
      have hsq4 : (a * a) * (twoQ * ((b + d) * (b + d))) < (a * a) * ((a + c) * (a + c)) :=
        lt_of_lt_of_le hsq2 hsq3
      have haa_pos : 0 < a * a := mul_pos hap hap
      have hia : 0 < OrderedField.inv (a * a) := inv_pos haa_pos
      have hres := mul_lt_mul_of_pos_left hsq4 hia
      have eL : OrderedField.inv (a * a) * ((a * a) * (twoQ * ((b + d) * (b + d)))) = twoQ * ((b + d) * (b + d)) := by
        rw [← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt haa_pos), OrderedField.one_mul]
      have eR : OrderedField.inv (a * a) * ((a * a) * ((a + c) * (a + c))) = (a + c) * (a + c) := by
        rw [← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt haa_pos), OrderedField.one_mul]
      rw [eL, eR] at hres
      exact le_of_lt hres
  · have hac_neg : a + c < 0 := lt_of_not_le hac
    by_cases hbd : (0 : Q) ≤ b + d
    · refine Or.inr (Or.inr ⟨hac_neg, hbd, ?_⟩)
      have hlin : d * (-(a + c)) < (-c) * (b + d) := by
        apply lt_of_sub_pos
        have eq : (-c) * (b + d) - d * (-(a + c)) = a * d - b * c := by
          simp only [sub_eq_add_neg, OrderedField.left_distrib, neg_add, neg_mul, mul_neg, neg_neg]
          rw [OrderedField.mul_comm c d, OrderedField.mul_comm c b, OrderedField.mul_comm d a]
          calc -(b * c) + -(d * c) + (a * d + d * c)
              = (-(d * c) + d * c) + (a * d + -(b * c)) := by ac_rfl
            _ = 0 + (a * d + -(b * c)) := by rw [OrderedField.add_left_neg]
            _ = a * d + -(b * c) := OrderedField.zero_add _
        rw [eq]; exact sub_pos_of_lt hcross
      have hL_nn : 0 ≤ d * (-(a + c)) := OrderedField.mul_nonneg hd (le_of_lt (neg_pos_of_neg hac_neg))
      have hR_pos : 0 < (-c) * (b + d) := lt_of_le_of_lt hL_nn hlin
      have hsq : (d * (-(a + c))) * (d * (-(a + c))) < ((-c) * (b + d)) * ((-c) * (b + d)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hlin) hL_nn) (mul_lt_mul_of_pos_right hlin hR_pos)
      have hsq2 : (twoQ * (d * d)) * ((a + c) * (a + c)) < (c * c) * (twoQ * ((b + d) * (b + d))) := by
        have e1 : (twoQ * (d * d)) * ((a + c) * (a + c)) = twoQ * ((d * (-(a + c))) * (d * (-(a + c)))) := by
          have hs : (-(a + c)) * (-(a + c)) = (a + c) * (a + c) := neg_mul_neg _ _
          calc (twoQ * (d * d)) * ((a + c) * (a + c)) = (twoQ * (d * d)) * ((-(a + c)) * (-(a + c))) := by rw [hs]
            _ = twoQ * ((d * (-(a + c))) * (d * (-(a + c)))) := by ac_rfl
        have e2 : (c * c) * (twoQ * ((b + d) * (b + d))) = twoQ * (((-c) * (b + d)) * ((-c) * (b + d))) := by
          have hs : (-c) * (-c) = c * c := neg_mul_neg _ _
          calc (c * c) * (twoQ * ((b + d) * (b + d))) = ((-c) * (-c)) * (twoQ * ((b + d) * (b + d))) := by rw [hs]
            _ = twoQ * (((-c) * (b + d)) * ((-c) * (b + d))) := by ac_rfl
        rw [e1, e2]
        exact mul_lt_mul_of_pos_left hsq zero_lt_two
      have hsq3 : (c * c) * (twoQ * ((b + d) * (b + d))) ≤ (twoQ * (d * d)) * (twoQ * ((b + d) * (b + d))) := by
        rw [OrderedField.mul_comm (c * c), OrderedField.mul_comm (twoQ * (d * d))]
        exact mul_le_mul_of_nonneg_left h2 (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (sq_nonneg (b + d)))
      have hsq4 : (twoQ * (d * d)) * ((a + c) * (a + c)) < (twoQ * (d * d)) * (twoQ * ((b + d) * (b + d))) :=
        lt_of_lt_of_le hsq2 hsq3
      have hd2_pos : 0 < twoQ * (d * d) := mul_pos zero_lt_two (mul_pos hdp hdp)
      have hres := mul_lt_mul_of_pos_left hsq4 (inv_pos hd2_pos)
      have eL : OrderedField.inv (twoQ * (d * d)) * ((twoQ * (d * d)) * ((a + c) * (a + c))) = (a + c) * (a + c) := by
        rw [← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hd2_pos), OrderedField.one_mul]
      have eR : OrderedField.inv (twoQ * (d * d)) * ((twoQ * (d * d)) * (twoQ * ((b + d) * (b + d)))) = twoQ * ((b + d) * (b + d)) := by
        rw [← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hd2_pos), OrderedField.one_mul]
      rw [eL, eR] at hres
      exact le_of_lt hres
    · exfalso
      have hbd_neg : b + d < 0 := lt_of_not_le hbd
      have ha_lt_nc : a < -c := by
        have := add_lt_add_left hac_neg (-c)
        rw [OrderedField.add_comm (-c) (a + c), OrderedField.add_assoc, add_right_neg, add_zero,
            OrderedField.add_comm (-c) 0, OrderedField.zero_add] at this
        exact this
      have hd_lt_nb : d < -b := by
        have := add_lt_add_left hbd_neg (-b)
        rw [OrderedField.add_comm (-b) (b + d), OrderedField.add_comm b d, OrderedField.add_assoc,
            add_right_neg, add_zero, OrderedField.add_comm (-b) 0, OrderedField.zero_add] at this
        exact this
      have ha2 : a * a < c * c := by
        have hnc : 0 < -c := neg_pos_of_neg hc
        have s1 : a * a ≤ a * (-c) := mul_le_mul_of_nonneg_left (le_of_lt ha_lt_nc) ha
        have s2 : a * (-c) < (-c) * (-c) := mul_lt_mul_of_pos_right ha_lt_nc hnc
        have s3 := lt_of_le_of_lt s1 s2
        rwa [neg_mul_neg] at s3
      have hd2 : twoQ * (d * d) < twoQ * (b * b) := by
        have hnb : 0 < -b := neg_pos_of_neg hb
        have s1 : d * d ≤ d * (-b) := mul_le_mul_of_nonneg_left (le_of_lt hd_lt_nb) hd
        have s2 : d * (-b) < (-b) * (-b) := mul_lt_mul_of_pos_right hd_lt_nb hnb
        have s3 := lt_of_le_of_lt s1 s2
        rw [neg_mul_neg] at s3
        exact mul_lt_mul_of_pos_left s3 zero_lt_two
      exact lt_irrefl (a * a) (lt_of_lt_of_le (lt_trans ha2 (lt_of_le_of_lt h2 hd2)) h1)

private theorem sq_le_sq_mono {u v : Q} (hu : 0 ≤ u) (h : u ≤ v) : u * u ≤ v * v := by
  have s1 : u * u ≤ u * v := mul_le_mul_of_nonneg_left h hu
  have s2 : v * u ≤ v * v := mul_le_mul_of_nonneg_left h (OrderedField.le_trans hu h)
  rw [OrderedField.mul_comm v u] at s2
  exact OrderedField.le_trans s1 s2

private theorem nonnegQS2_add {x y : QSqrt2} (hx : nonnegQS2 x) (hy : nonnegQS2 y) :
    nonnegQS2 (x + y) := by
  change nonnegQS2 ⟨x.a + y.a, x.b + y.b⟩
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, h1⟩ | ⟨ha, hb, h1⟩
  · rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, h2⟩ | ⟨hc, hd, h2⟩
    · exact Or.inl ⟨add_nonneg ha hc, add_nonneg hb hd⟩
    · by_cases hbd : (0 : Q) ≤ x.b + y.b
      · exact Or.inl ⟨add_nonneg ha hc, hbd⟩
      · have hbd_neg : x.b + y.b < 0 := lt_of_not_le hbd
        refine Or.inr (Or.inl ⟨add_nonneg ha hc, hbd_neg, ?_⟩)
        have hsub : 0 ≤ -(x.b + y.b) := le_of_lt (neg_pos_of_neg hbd_neg)
        have hle_d : -(x.b + y.b) ≤ -y.b := by
          rw [neg_add]
          have t := add_le_add_right (neg_le_neg hb) (-y.b)
          rwa [neg_zero, OrderedField.zero_add] at t
        have hsq_b : (x.b + y.b) * (x.b + y.b) ≤ y.b * y.b := by
          have s := sq_le_sq_mono hsub hle_d
          rwa [neg_mul_neg, neg_mul_neg] at s
        have hsq_a : y.a * y.a ≤ (x.a + y.a) * (x.a + y.a) := by
          have hle_a : y.a ≤ x.a + y.a := by
            have := add_le_add_right ha y.a; rwa [OrderedField.zero_add] at this
          exact sq_le_sq_mono hc hle_a
        exact OrderedField.le_trans (mul_le_mul_of_nonneg_left hsq_b (le_of_lt zero_lt_two))
          (OrderedField.le_trans h2 hsq_a)
    · by_cases hac : (0 : Q) ≤ x.a + y.a
      · exact Or.inl ⟨hac, add_nonneg hb hd⟩
      · have hac_neg : x.a + y.a < 0 := lt_of_not_le hac
        refine Or.inr (Or.inr ⟨hac_neg, add_nonneg hb hd, ?_⟩)
        have hsub : 0 ≤ -(x.a + y.a) := le_of_lt (neg_pos_of_neg hac_neg)
        have hle_c : -(x.a + y.a) ≤ -y.a := by
          rw [neg_add]
          have t := add_le_add_right (neg_le_neg ha) (-y.a)
          rwa [neg_zero, OrderedField.zero_add] at t
        have hsq_a : (x.a + y.a) * (x.a + y.a) ≤ y.a * y.a := by
          have s := sq_le_sq_mono hsub hle_c
          rwa [neg_mul_neg, neg_mul_neg] at s
        have hsq_b : y.b * y.b ≤ (x.b + y.b) * (x.b + y.b) := by
          have hle_b : y.b ≤ x.b + y.b := by
            have := add_le_add_right hb y.b; rwa [OrderedField.zero_add] at this
          exact sq_le_sq_mono hd hle_b
        exact OrderedField.le_trans hsq_a (OrderedField.le_trans h2
          (mul_le_mul_of_nonneg_left hsq_b (le_of_lt zero_lt_two)))
  · rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, h2⟩ | ⟨hc, hd, h2⟩
    · by_cases hbd : (0 : Q) ≤ x.b + y.b
      · exact Or.inl ⟨add_nonneg ha hc, hbd⟩
      · have hbd_neg : x.b + y.b < 0 := lt_of_not_le hbd
        refine Or.inr (Or.inl ⟨add_nonneg ha hc, hbd_neg, ?_⟩)
        have hsub : 0 ≤ -(x.b + y.b) := le_of_lt (neg_pos_of_neg hbd_neg)
        have hle_b : -(x.b + y.b) ≤ -x.b := by
          rw [neg_add]
          have t := OrderedField.add_le_add_left (-y.b) 0 (-x.b) (by
            have := neg_le_neg hd; rwa [neg_zero] at this)
          rwa [add_zero] at t
        have hsq_b : (x.b + y.b) * (x.b + y.b) ≤ x.b * x.b := by
          have s := sq_le_sq_mono hsub hle_b
          rwa [neg_mul_neg, neg_mul_neg] at s
        have hsq_a : x.a * x.a ≤ (x.a + y.a) * (x.a + y.a) := by
          have hle_a : x.a ≤ x.a + y.a := by
            have := OrderedField.add_le_add_left 0 y.a x.a hc; rwa [add_zero] at this
          exact sq_le_sq_mono ha hle_a
        exact OrderedField.le_trans (mul_le_mul_of_nonneg_left hsq_b (le_of_lt zero_lt_two))
          (OrderedField.le_trans h1 hsq_a)
    · refine Or.inr (Or.inl ⟨add_nonneg ha hc, add_neg_Q hb hd, ?_⟩)
      have hnb : 0 < -x.b := neg_pos_of_neg hb
      have hnd : 0 < -y.b := neg_pos_of_neg hd
      have hmul : (twoQ * ((-x.b) * (-y.b))) * (twoQ * ((-x.b) * (-y.b))) ≤ (x.a * y.a) * (x.a * y.a) := by
        have eL : (twoQ * ((-x.b) * (-y.b))) * (twoQ * ((-x.b) * (-y.b)))
            = (twoQ * (x.b * x.b)) * (twoQ * (y.b * y.b)) := by
          have sbx : (-x.b) * (-x.b) = x.b * x.b := neg_mul_neg _ _
          have sby : (-y.b) * (-y.b) = y.b * y.b := neg_mul_neg _ _
          calc (twoQ * ((-x.b) * (-y.b))) * (twoQ * ((-x.b) * (-y.b)))
              = (twoQ * ((-x.b) * (-x.b))) * (twoQ * ((-y.b) * (-y.b))) := by ac_rfl
            _ = (twoQ * (x.b * x.b)) * (twoQ * (y.b * y.b)) := by rw [sbx, sby]
        have eR : (x.a * y.a) * (x.a * y.a) = (x.a * x.a) * (y.a * y.a) := by ac_rfl
        rw [eL, eR]
        have s1 : (twoQ * (x.b * x.b)) * (twoQ * (y.b * y.b)) ≤ (x.a * x.a) * (twoQ * (y.b * y.b)) := by
          rw [OrderedField.mul_comm (twoQ * (x.b * x.b)) (twoQ * (y.b * y.b)),
              OrderedField.mul_comm (x.a * x.a) (twoQ * (y.b * y.b))]
          exact mul_le_mul_of_nonneg_left h1 (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (sq_nonneg y.b))
        have s2 : (x.a * x.a) * (twoQ * (y.b * y.b)) ≤ (x.a * x.a) * (y.a * y.a) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg x.a)
        exact OrderedField.le_trans s1 s2
      have hcross : twoQ * ((-x.b) * (-y.b)) ≤ x.a * y.a :=
        sq_le_sq_of_nonneg (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (OrderedField.mul_nonneg (le_of_lt hnb) (le_of_lt hnd)))
          (OrderedField.mul_nonneg ha hc) hmul
      have hbd_id : twoQ * ((x.b + y.b) * (x.b + y.b))
          = twoQ * (x.b * x.b) + twoQ * (y.b * y.b) + twoQ * (twoQ * ((-x.b) * (-y.b))) := by
        have h1' : (x.b + y.b) * (x.b + y.b) = x.b * x.b + y.b * y.b + twoQ * ((-x.b) * (-y.b)) := by
          rw [neg_mul_neg]
          unfold twoQ; simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul]
          rw [OrderedField.mul_comm y.b x.b, OrderedField.add_comm (x.b * y.b) (y.b * y.b),
              OrderedField.add_assoc (x.b * x.b) (x.b * y.b) (y.b * y.b + x.b * y.b),
              add_left_comm (x.b * y.b) (y.b * y.b) (x.b * y.b), ← OrderedField.add_assoc]
        rw [h1', OrderedField.left_distrib, OrderedField.left_distrib]
      have hac_id : (x.a + y.a) * (x.a + y.a) = x.a * x.a + y.a * y.a + twoQ * (x.a * y.a) := by
        unfold twoQ; simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul]
        rw [OrderedField.mul_comm y.a x.a, OrderedField.add_comm (x.a * y.a) (y.a * y.a),
            OrderedField.add_assoc (x.a * x.a) (x.a * y.a) (y.a * y.a + x.a * y.a),
            add_left_comm (x.a * y.a) (y.a * y.a) (x.a * y.a), ← OrderedField.add_assoc]
      rw [hbd_id, hac_id]
      exact add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left hcross (le_of_lt zero_lt_two))
    · exact add_opp_nonneg ha hb h1 hc hd h2
  · rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, h2⟩ | ⟨hc, hd, h2⟩
    · by_cases hac : (0 : Q) ≤ x.a + y.a
      · exact Or.inl ⟨hac, add_nonneg hb hd⟩
      · have hac_neg : x.a + y.a < 0 := lt_of_not_le hac
        refine Or.inr (Or.inr ⟨hac_neg, add_nonneg hb hd, ?_⟩)
        have hsub : 0 ≤ -(x.a + y.a) := le_of_lt (neg_pos_of_neg hac_neg)
        have hle_a : -(x.a + y.a) ≤ -x.a := by
          rw [neg_add]
          have t := OrderedField.add_le_add_left (-y.a) 0 (-x.a) (by
            have := neg_le_neg hc; rwa [neg_zero] at this)
          rwa [add_zero] at t
        have hsq_a : (x.a + y.a) * (x.a + y.a) ≤ x.a * x.a := by
          have s := sq_le_sq_mono hsub hle_a
          rwa [neg_mul_neg, neg_mul_neg] at s
        have hsq_b : x.b * x.b ≤ (x.b + y.b) * (x.b + y.b) := by
          have hle_b : x.b ≤ x.b + y.b := by
            have := OrderedField.add_le_add_left 0 y.b x.b hd; rwa [add_zero] at this
          exact sq_le_sq_mono hb hle_b
        exact OrderedField.le_trans hsq_a (OrderedField.le_trans h1
          (mul_le_mul_of_nonneg_left hsq_b (le_of_lt zero_lt_two)))
    · have h := add_opp_nonneg hc hd h2 ha hb h1
      rwa [OrderedField.add_comm y.a x.a, OrderedField.add_comm y.b x.b] at h
    · refine Or.inr (Or.inr ⟨add_neg_Q ha hc, add_nonneg hb hd, ?_⟩)
      have hna : 0 < -x.a := neg_pos_of_neg ha
      have hnc : 0 < -y.a := neg_pos_of_neg hc
      have hmul : ((-x.a) * (-y.a)) * ((-x.a) * (-y.a)) ≤ (twoQ * (x.b * y.b)) * (twoQ * (x.b * y.b)) := by
        have eL : ((-x.a) * (-y.a)) * ((-x.a) * (-y.a)) = (x.a * x.a) * (y.a * y.a) := by
          have sax : (-x.a) * (-x.a) = x.a * x.a := neg_mul_neg _ _
          have say : (-y.a) * (-y.a) = y.a * y.a := neg_mul_neg _ _
          calc ((-x.a) * (-y.a)) * ((-x.a) * (-y.a))
              = ((-x.a) * (-x.a)) * ((-y.a) * (-y.a)) := by ac_rfl
            _ = (x.a * x.a) * (y.a * y.a) := by rw [sax, say]
        have eR : (twoQ * (x.b * y.b)) * (twoQ * (x.b * y.b))
            = (twoQ * (x.b * x.b)) * (twoQ * (y.b * y.b)) := by ac_rfl
        rw [eL, eR]
        have s1 : (x.a * x.a) * (y.a * y.a) ≤ (twoQ * (x.b * x.b)) * (y.a * y.a) := by
          rw [OrderedField.mul_comm (x.a * x.a) (y.a * y.a),
              OrderedField.mul_comm (twoQ * (x.b * x.b)) (y.a * y.a)]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg y.a)
        have s2 : (twoQ * (x.b * x.b)) * (y.a * y.a) ≤ (twoQ * (x.b * x.b)) * (twoQ * (y.b * y.b)) :=
          mul_le_mul_of_nonneg_left h2 (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (sq_nonneg x.b))
        exact OrderedField.le_trans s1 s2
      have hcross : (-x.a) * (-y.a) ≤ twoQ * (x.b * y.b) :=
        sq_le_sq_of_nonneg (OrderedField.mul_nonneg (le_of_lt hna) (le_of_lt hnc))
          (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (OrderedField.mul_nonneg hb hd)) hmul
      have hac_id : (x.a + y.a) * (x.a + y.a) = x.a * x.a + y.a * y.a + twoQ * ((-x.a) * (-y.a)) := by
        rw [neg_mul_neg]; unfold twoQ; simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul]
        rw [OrderedField.mul_comm y.a x.a, OrderedField.add_comm (x.a * y.a) (y.a * y.a),
            OrderedField.add_assoc (x.a * x.a) (x.a * y.a) (y.a * y.a + x.a * y.a),
            add_left_comm (x.a * y.a) (y.a * y.a) (x.a * y.a), ← OrderedField.add_assoc]
      have hbd_id : twoQ * ((x.b + y.b) * (x.b + y.b))
          = twoQ * (x.b * x.b) + twoQ * (y.b * y.b) + twoQ * (twoQ * (x.b * y.b)) := by
        have h1' : (x.b + y.b) * (x.b + y.b) = x.b * x.b + y.b * y.b + twoQ * (x.b * y.b) := by
          unfold twoQ; simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul]
          rw [OrderedField.mul_comm y.b x.b, OrderedField.add_comm (x.b * y.b) (y.b * y.b),
              OrderedField.add_assoc (x.b * x.b) (x.b * y.b) (y.b * y.b + x.b * y.b),
              add_left_comm (x.b * y.b) (y.b * y.b) (x.b * y.b), ← OrderedField.add_assoc]
        rw [h1', OrderedField.left_distrib, OrderedField.left_distrib]
      rw [hac_id, hbd_id]
      exact add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left hcross (le_of_lt zero_lt_two))

private theorem normQS2_mul (x y : QSqrt2) :
    normQS2 (x * y) = normQS2 x * normQS2 y := by
  change (x.a * y.a + twoQ * (x.b * y.b)) * (x.a * y.a + twoQ * (x.b * y.b))
       - twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a))
     = (x.a * x.a - twoQ * (x.b * x.b)) * (y.a * y.a - twoQ * (y.b * y.b))
  have sq_expand : ∀ u v : Q, (u + v) * (u + v) = (u * u + v * v) + (u * v + u * v) := by
    intro u v
    rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.mul_comm v u]
    rw [OrderedField.add_comm (u * v) (v * v),
        OrderedField.add_assoc (u * u) (u * v) (v * v + u * v),
        add_left_comm (u * v) (v * v) (u * v), ← OrderedField.add_assoc]
  have e_mid : twoQ * (x.a * y.a * (twoQ * (x.b * y.b)))
             = (x.a * y.a) * (twoQ * (x.b * y.b)) + (x.a * y.a) * (twoQ * (x.b * y.b)) := by
    unfold twoQ; rw [right_distrib, OrderedField.one_mul]
  have e_cross : (x.a * y.a) * (twoQ * (x.b * y.b)) = twoQ * ((x.a * y.b) * (x.b * y.a)) := by ac_rfl
  have h1 : (x.a * y.a + twoQ * (x.b * y.b)) * (x.a * y.a + twoQ * (x.b * y.b))
      = ((x.a * x.a) * (y.a * y.a) + (twoQ * (x.b * x.b)) * (twoQ * (y.b * y.b)))
        + twoQ * (x.a * y.a * (twoQ * (x.b * y.b))) := by
    rw [sq_expand, e_mid]
    have eA : (x.a * y.a) * (x.a * y.a) = (x.a * x.a) * (y.a * y.a) := by ac_rfl
    have eB : (twoQ * (x.b * y.b)) * (twoQ * (x.b * y.b)) = (twoQ * (x.b * x.b)) * (twoQ * (y.b * y.b)) := by ac_rfl
    rw [eA, eB]
  have h2 : twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a))
      = ((x.a * x.a) * (twoQ * (y.b * y.b)) + (twoQ * (x.b * x.b)) * (y.a * y.a))
        + twoQ * (x.a * y.a * (twoQ * (x.b * y.b))) := by
    rw [sq_expand, OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
    have eA : twoQ * ((x.a * y.b) * (x.a * y.b)) = (x.a * x.a) * (twoQ * (y.b * y.b)) := by ac_rfl
    have eB : twoQ * ((x.b * y.a) * (x.b * y.a)) = (twoQ * (x.b * x.b)) * (y.a * y.a) := by ac_rfl
    have eM : twoQ * ((x.a * y.b) * (x.b * y.a)) + twoQ * ((x.a * y.b) * (x.b * y.a))
            = twoQ * (x.a * y.a * (twoQ * (x.b * y.b))) := by
      rw [e_mid, e_cross]
    rw [eA, eB, eM]
  have hsub_id : ∀ A B M : Q, (A + M) - (B + M) = A - B := by
    intro A B M
    rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-B) (-M), ← OrderedField.add_assoc M (-M) (-B),
        add_right_neg, OrderedField.zero_add]
  rw [h1, h2, hsub_id]
  simp only [sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_mul, mul_neg]
  simp only [neg_add, neg_neg]
  rw [OrderedField.add_assoc (x.a * x.a * (y.a * y.a)) (twoQ * (x.b * x.b) * (twoQ * (y.b * y.b))),
      OrderedField.add_comm (twoQ * (x.b * x.b) * (twoQ * (y.b * y.b))),
      OrderedField.add_comm (-((x.a * x.a) * (twoQ * (y.b * y.b)))) (-(twoQ * (x.b * x.b) * (y.a * y.a))),
      OrderedField.add_assoc (-(twoQ * (x.b * x.b) * (y.a * y.a))),
      ← OrderedField.add_assoc]

private theorem nonnegQS2_mul_half {a b c d : Q} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : nonnegQS2 ⟨c, d⟩) :
    nonnegQS2 ⟨a * c + twoQ * (b * d), a * d + b * c⟩ := by
  rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, h2⟩ | ⟨hc, hd, h2⟩
  · exact Or.inl ⟨add_nonneg (OrderedField.mul_nonneg ha hc) (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (OrderedField.mul_nonneg hb hd)),
                   add_nonneg (OrderedField.mul_nonneg ha hd) (OrderedField.mul_nonneg hb hc)⟩
  · by_cases h1 : (0 : Q) ≤ a * c + twoQ * (b * d)
    · by_cases h3 : (0 : Q) ≤ a * d + b * c
      · exact Or.inl ⟨h1, h3⟩
      · have h3n : a * d + b * c < 0 := lt_of_not_le h3
        refine Or.inr (Or.inl ⟨h1, h3n, ?_⟩)
        have hbc_lt : b * c < a * (-d) := by
          have := add_lt_add_left h3n (a * (-d))
          rw [mul_neg, OrderedField.add_comm (-(a * d)) (a * d + b * c), OrderedField.add_comm (a * d) (b * c),
              OrderedField.add_assoc, add_right_neg, add_zero, add_zero] at this
          rwa [← mul_neg] at this
        have hnd : 0 < -d := neg_pos_of_neg hd
        have hcp : 0 < c := pos_a_of_neg_b hc hd h2
        have hsq : (b * b) * (c * c) < (a * a) * (d * d) := by
          have hbc_nn : 0 ≤ b * c := OrderedField.mul_nonneg hb (le_of_lt hcp)
          have had_pos : 0 < a * (-d) := lt_of_le_of_lt hbc_nn hbc_lt
          have s1 := mul_lt_mul_of_pos_right hbc_lt had_pos
          have s2 := mul_le_mul_of_nonneg_left (le_of_lt hbc_lt) hbc_nn
          rw [OrderedField.mul_comm (b * c)] at s2
          have s3 := lt_of_le_of_lt s2 s1
          have e1 : (b * c) * (b * c) = (b * b) * (c * c) := by ac_rfl
          have e2 : (a * (-d)) * (a * (-d)) = (a * a) * (d * d) := by rw [← neg_mul_neg d d]; ac_rfl
          rwa [e1, e2] at s3
        have hba : twoQ * (b * b) < a * a := by
          have s1 : (twoQ * (b * b)) * (c * c) < (a * a) * (twoQ * (d * d)) := by
            have e1 : (twoQ * (b * b)) * (c * c) = twoQ * ((b * b) * (c * c)) := by ac_rfl
            have e2 : (a * a) * (twoQ * (d * d)) = twoQ * ((a * a) * (d * d)) := by ac_rfl
            rw [e1, e2]; exact mul_lt_mul_of_pos_left hsq zero_lt_two
          have s2 : (a * a) * (twoQ * (d * d)) ≤ (a * a) * (c * c) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
          have s3 := lt_of_lt_of_le s1 s2
          have hcc_pos : 0 < c * c := mul_pos hcp hcp
          have res := mul_lt_mul_of_pos_right s3 (inv_pos hcc_pos)
          rw [OrderedField.mul_assoc (twoQ * (b * b)), OrderedField.mul_assoc (a * a),
              OrderedField.mul_inv_cancel (c * c) (ne_of_gt hcc_pos), mul_one, mul_one] at res
          exact res
        have hnorm : 0 ≤ normQS2 (⟨a, b⟩ * ⟨c, d⟩) := by
          rw [normQS2_mul]
          exact OrderedField.mul_nonneg (sub_nonneg_of_le (le_of_lt hba)) (sub_nonneg_of_le h2)
        change 0 ≤ (a * c + twoQ * (b * d)) * (a * c + twoQ * (b * d))
                 - twoQ * ((a * d + b * c) * (a * d + b * c)) at hnorm
        have hsub := add_le_add_right hnorm (twoQ * ((a * d + b * c) * (a * d + b * c)))
        rwa [OrderedField.zero_add, sub_add_cancel] at hsub
    · have h1n : a * c + twoQ * (b * d) < 0 := lt_of_not_le h1
      have hac_lt : a * c < twoQ * (b * (-d)) := by
        have := add_lt_add_left h1n (twoQ * (b * (-d)))
        rw [mul_neg, mul_neg, OrderedField.add_comm (-(twoQ * (b * d))), OrderedField.add_assoc,
            add_right_neg, add_zero, add_zero] at this
        rwa [← mul_neg, ← mul_neg] at this
      have hcp : 0 < c := pos_a_of_neg_b hc hd h2
      have hac_nn : 0 ≤ a * c := OrderedField.mul_nonneg ha (le_of_lt hcp)
      have hbd_pos : 0 < twoQ * (b * (-d)) := lt_of_le_of_lt hac_nn hac_lt
      have hsq : (a * a) * (c * c) < (twoQ * (b * b)) * (twoQ * (d * d)) := by
        have s1 := mul_lt_mul_of_pos_right hac_lt hbd_pos
        have s2 := mul_le_mul_of_nonneg_left (le_of_lt hac_lt) hac_nn
        rw [OrderedField.mul_comm (a * c)] at s2
        have s3 := lt_of_le_of_lt s2 s1
        have e1 : (a * c) * (a * c) = (a * a) * (c * c) := by ac_rfl
        have e2 : (twoQ * (b * (-d))) * (twoQ * (b * (-d))) = (twoQ * (b * b)) * (twoQ * (d * d)) := by
          rw [← neg_mul_neg d d]; ac_rfl
        rwa [e1, e2] at s3
      have hab : a * a < twoQ * (b * b) := by
        have s1 : (a * a) * (c * c) < (twoQ * (b * b)) * (c * c) :=
          lt_of_lt_of_le hsq (mul_le_mul_of_nonneg_left h2 (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (sq_nonneg b)))
        have hcc_pos : 0 < c * c := mul_pos hcp hcp
        have res := mul_lt_mul_of_pos_right s1 (inv_pos hcc_pos)
        rw [OrderedField.mul_assoc (a * a), OrderedField.mul_assoc (twoQ * (b * b)),
            OrderedField.mul_inv_cancel (c * c) (ne_of_gt hcc_pos), mul_one, mul_one] at res
        exact res
      by_cases h3 : (0 : Q) ≤ a * d + b * c
      · refine Or.inr (Or.inr ⟨h1n, h3, ?_⟩)
        have hnorm : normQS2 (⟨a, b⟩ * ⟨c, d⟩) ≤ 0 := by
          rw [normQS2_mul]
          have hna : normQS2 ⟨a, b⟩ ≤ 0 := by
            unfold normQS2; rw [sub_eq_add_neg]
            have t := add_le_add_right (le_of_lt hab) (-(twoQ * (b * b)))
            rwa [add_right_neg] at t
          have hnc : 0 ≤ normQS2 ⟨c, d⟩ := sub_nonneg_of_le h2
          have := OrderedField.mul_nonneg (by
            have := neg_le_neg hna; rwa [neg_zero] at this) hnc
          rw [neg_mul] at this
          have t := neg_le_neg this; rwa [neg_neg, neg_zero] at t
        change (a * c + twoQ * (b * d)) * (a * c + twoQ * (b * d))
               - twoQ * ((a * d + b * c) * (a * d + b * c)) ≤ 0 at hnorm
        have hsub := add_le_add_right hnorm (twoQ * ((a * d + b * c) * (a * d + b * c)))
        rwa [OrderedField.zero_add, sub_add_cancel] at hsub
      · exfalso
        have h3n : a * d + b * c < 0 := lt_of_not_le h3
        have hbc_lt : b * c < a * (-d) := by
          have := add_lt_add_left h3n (a * (-d))
          rw [mul_neg, OrderedField.add_comm (-(a * d)) (a * d + b * c), OrderedField.add_comm (a * d) (b * c),
              OrderedField.add_assoc, add_right_neg, add_zero, add_zero] at this
          rwa [← mul_neg] at this
        have hbc_nn : 0 ≤ b * c := OrderedField.mul_nonneg hb (le_of_lt hcp)
        have had_pos : 0 < a * (-d) := lt_of_le_of_lt hbc_nn hbc_lt
        have hsq' : (b * b) * (c * c) < (a * a) * (d * d) := by
          have s1 := mul_lt_mul_of_pos_right hbc_lt had_pos
          have s2 := mul_le_mul_of_nonneg_left (le_of_lt hbc_lt) hbc_nn
          rw [OrderedField.mul_comm (b * c)] at s2
          have s3 := lt_of_le_of_lt s2 s1
          have e1 : (b * c) * (b * c) = (b * b) * (c * c) := by ac_rfl
          have e2 : (a * (-d)) * (a * (-d)) = (a * a) * (d * d) := by rw [← neg_mul_neg d d]; ac_rfl
          rwa [e1, e2] at s3
        have hba' : twoQ * (b * b) < a * a := by
          have s1 : (twoQ * (b * b)) * (c * c) < (a * a) * (twoQ * (d * d)) := by
            have e1 : (twoQ * (b * b)) * (c * c) = twoQ * ((b * b) * (c * c)) := by ac_rfl
            have e2 : (a * a) * (twoQ * (d * d)) = twoQ * ((a * a) * (d * d)) := by ac_rfl
            rw [e1, e2]; exact mul_lt_mul_of_pos_left hsq' zero_lt_two
          have s2 := lt_of_lt_of_le s1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg a))
          have hcc_pos : 0 < c * c := mul_pos hcp hcp
          have res := mul_lt_mul_of_pos_right s2 (inv_pos hcc_pos)
          rw [OrderedField.mul_assoc (twoQ * (b * b)), OrderedField.mul_assoc (a * a),
              OrderedField.mul_inv_cancel (c * c) (ne_of_gt hcc_pos), mul_one, mul_one] at res
          exact res
        exact lt_irrefl (a * a) (lt_trans hab hba')
  · by_cases h1 : (0 : Q) ≤ a * c + twoQ * (b * d)
    · by_cases h3 : (0 : Q) ≤ a * d + b * c
      · exact Or.inl ⟨h1, h3⟩
      · have h3n : a * d + b * c < 0 := lt_of_not_le h3
        refine Or.inr (Or.inl ⟨h1, h3n, ?_⟩)
        have had_lt : a * d < b * (-c) := by
          have := add_lt_add_left h3n (b * (-c))
          rw [mul_neg, OrderedField.add_comm (-(b * c)), OrderedField.add_assoc, add_right_neg, add_zero, add_zero] at this
          rwa [← mul_neg] at this
        have hdp : 0 < d := pos_d_of_neg_c hc hd h2
        have had_nn : 0 ≤ a * d := OrderedField.mul_nonneg ha (le_of_lt hdp)
        have hbc_pos : 0 < b * (-c) := lt_of_le_of_lt had_nn had_lt
        have hsq : (a * a) * (d * d) < (b * b) * (c * c) := by
          have s1 := mul_lt_mul_of_pos_right had_lt hbc_pos
          have s2 := mul_le_mul_of_nonneg_left (le_of_lt had_lt) had_nn
          rw [OrderedField.mul_comm (a * d)] at s2
          have s3 := lt_of_le_of_lt s2 s1
          have e1 : (a * d) * (a * d) = (a * a) * (d * d) := by ac_rfl
          have e2 : (b * (-c)) * (b * (-c)) = (b * b) * (c * c) := by rw [← neg_mul_neg c c]; ac_rfl
          rwa [e1, e2] at s3
        have hab : a * a < twoQ * (b * b) := by
          have s1 : (a * a) * (twoQ * (d * d)) < (twoQ * (b * b)) * (c * c) := by
            have e1 : (a * a) * (twoQ * (d * d)) = twoQ * ((a * a) * (d * d)) := by ac_rfl
            have e2 : (twoQ * (b * b)) * (c * c) = twoQ * ((b * b) * (c * c)) := by ac_rfl
            rw [e1, e2]; exact mul_lt_mul_of_pos_left hsq zero_lt_two
          have s2 : (twoQ * (b * b)) * (c * c) ≤ (twoQ * (b * b)) * (twoQ * (d * d)) :=
            mul_le_mul_of_nonneg_left h2 (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (sq_nonneg b))
          have s3 := lt_of_lt_of_le s1 s2
          have hdd_pos : 0 < twoQ * (d * d) := mul_pos zero_lt_two (mul_pos hdp hdp)
          have res := mul_lt_mul_of_pos_right s3 (inv_pos hdd_pos)
          rw [OrderedField.mul_assoc (a * a), OrderedField.mul_assoc (twoQ * (b * b)),
              OrderedField.mul_inv_cancel (twoQ * (d * d)) (ne_of_gt hdd_pos), mul_one, mul_one] at res
          exact res
        have hnorm : 0 ≤ normQS2 (⟨a, b⟩ * ⟨c, d⟩) := by
          rw [normQS2_mul]
          have hna : normQS2 ⟨a, b⟩ ≤ 0 := by
            unfold normQS2; rw [sub_eq_add_neg]
            have t := add_le_add_right (le_of_lt hab) (-(twoQ * (b * b)))
            rwa [add_right_neg] at t
          have hnc : normQS2 ⟨c, d⟩ ≤ 0 := by
            unfold normQS2; rw [sub_eq_add_neg]
            have t := add_le_add_right h2 (-(twoQ * (d * d)))
            rwa [add_right_neg] at t
          have := OrderedField.mul_nonneg (by have := neg_le_neg hna; rwa [neg_zero] at this)
                                          (by have := neg_le_neg hnc; rwa [neg_zero] at this)
          rwa [neg_mul_neg] at this
        change 0 ≤ (a * c + twoQ * (b * d)) * (a * c + twoQ * (b * d))
                 - twoQ * ((a * d + b * c) * (a * d + b * c)) at hnorm
        have hsub := add_le_add_right hnorm (twoQ * ((a * d + b * c) * (a * d + b * c)))
        rwa [OrderedField.zero_add, sub_add_cancel] at hsub
    · have h1n : a * c + twoQ * (b * d) < 0 := lt_of_not_le h1
      have hbd_lt : twoQ * (b * d) < a * (-c) := by
        have := add_lt_add_left h1n (a * (-c))
        rw [mul_neg, OrderedField.add_comm (-(a * c)), OrderedField.add_comm (a * c),
            OrderedField.add_assoc, add_right_neg, add_zero, add_zero] at this
        rwa [← mul_neg] at this
      have hdp : 0 < d := pos_d_of_neg_c hc hd h2
      have hbd_nn : 0 ≤ twoQ * (b * d) :=
        OrderedField.mul_nonneg (le_of_lt zero_lt_two) (OrderedField.mul_nonneg hb (le_of_lt hdp))
      have hac_pos : 0 < a * (-c) := lt_of_le_of_lt hbd_nn hbd_lt
      have hsq : (twoQ * (b * b)) * (twoQ * (d * d)) < (a * a) * (c * c) := by
        have s1 := mul_lt_mul_of_pos_right hbd_lt hac_pos
        have s2 := mul_le_mul_of_nonneg_left (le_of_lt hbd_lt) hbd_nn
        rw [OrderedField.mul_comm (twoQ * (b * d))] at s2
        have s3 := lt_of_le_of_lt s2 s1
        have e1 : (twoQ * (b * d)) * (twoQ * (b * d)) = (twoQ * (b * b)) * (twoQ * (d * d)) := by ac_rfl
        have e2 : (a * (-c)) * (a * (-c)) = (a * a) * (c * c) := by rw [← neg_mul_neg c c]; ac_rfl
        rwa [e1, e2] at s3
      have hba : twoQ * (b * b) < a * a := by
        have s1 : (twoQ * (b * b)) * (twoQ * (d * d)) < (a * a) * (twoQ * (d * d)) :=
          lt_of_lt_of_le hsq (mul_le_mul_of_nonneg_left h2 (sq_nonneg a))
        have hdd_pos : 0 < twoQ * (d * d) := mul_pos zero_lt_two (mul_pos hdp hdp)
        have res := mul_lt_mul_of_pos_right s1 (inv_pos hdd_pos)
        rw [OrderedField.mul_assoc (twoQ * (b * b)), OrderedField.mul_assoc (a * a),
            OrderedField.mul_inv_cancel (twoQ * (d * d)) (ne_of_gt hdd_pos), mul_one, mul_one] at res
        exact res
      by_cases h3 : (0 : Q) ≤ a * d + b * c
      · refine Or.inr (Or.inr ⟨h1n, h3, ?_⟩)
        have hnorm : normQS2 (⟨a, b⟩ * ⟨c, d⟩) ≤ 0 := by
          rw [normQS2_mul]
          have hna : 0 ≤ normQS2 ⟨a, b⟩ := sub_nonneg_of_le (le_of_lt hba)
          have hnc : normQS2 ⟨c, d⟩ ≤ 0 := by
            unfold normQS2; rw [sub_eq_add_neg]
            have t := add_le_add_right h2 (-(twoQ * (d * d)))
            rwa [add_right_neg] at t
          have := OrderedField.mul_nonneg hna (by have := neg_le_neg hnc; rwa [neg_zero] at this)
          rw [mul_neg] at this
          have t := neg_le_neg this; rwa [neg_neg, neg_zero] at t
        change (a * c + twoQ * (b * d)) * (a * c + twoQ * (b * d))
               - twoQ * ((a * d + b * c) * (a * d + b * c)) ≤ 0 at hnorm
        have hsub := add_le_add_right hnorm (twoQ * ((a * d + b * c) * (a * d + b * c)))
        rwa [OrderedField.zero_add, sub_add_cancel] at hsub
      · exfalso
        have h3n : a * d + b * c < 0 := lt_of_not_le h3
        have had_lt : a * d < b * (-c) := by
          have := add_lt_add_left h3n (b * (-c))
          rw [mul_neg, OrderedField.add_comm (-(b * c)), OrderedField.add_assoc, add_right_neg, add_zero, add_zero] at this
          rwa [← mul_neg] at this
        have had_nn : 0 ≤ a * d := OrderedField.mul_nonneg ha (le_of_lt hdp)
        have hbc_pos : 0 < b * (-c) := lt_of_le_of_lt had_nn had_lt
        have hsq' : (a * a) * (d * d) < (b * b) * (c * c) := by
          have s1 := mul_lt_mul_of_pos_right had_lt hbc_pos
          have s2 := mul_le_mul_of_nonneg_left (le_of_lt had_lt) had_nn
          rw [OrderedField.mul_comm (a * d)] at s2
          have s3 := lt_of_le_of_lt s2 s1
          have e1 : (a * d) * (a * d) = (a * a) * (d * d) := by ac_rfl
          have e2 : (b * (-c)) * (b * (-c)) = (b * b) * (c * c) := by rw [← neg_mul_neg c c]; ac_rfl
          rwa [e1, e2] at s3
        have hab' : a * a < twoQ * (b * b) := by
          have s1 : (a * a) * (twoQ * (d * d)) < (twoQ * (b * b)) * (c * c) := by
            have e1 : (a * a) * (twoQ * (d * d)) = twoQ * ((a * a) * (d * d)) := by ac_rfl
            have e2 : (twoQ * (b * b)) * (c * c) = twoQ * ((b * b) * (c * c)) := by ac_rfl
            rw [e1, e2]; exact mul_lt_mul_of_pos_left hsq' zero_lt_two
          have s2 := lt_of_lt_of_le s1 (mul_le_mul_of_nonneg_left h2 (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (sq_nonneg b)))
          have hdd_pos : 0 < twoQ * (d * d) := mul_pos zero_lt_two (mul_pos hdp hdp)
          have res := mul_lt_mul_of_pos_right s2 (inv_pos hdd_pos)
          rw [OrderedField.mul_assoc (a * a), OrderedField.mul_assoc (twoQ * (b * b)),
              OrderedField.mul_inv_cancel (twoQ * (d * d)) (ne_of_gt hdd_pos), mul_one, mul_one] at res
          exact res
        exact lt_irrefl (a * a) (lt_trans hab' hba)

private theorem nonnegQS2_mul {x y : QSqrt2} (hx : nonnegQS2 x) (hy : nonnegQS2 y) :
    nonnegQS2 (x * y) := by
  change nonnegQS2 ⟨x.a * y.a + twoQ * (x.b * y.b), x.a * y.b + x.b * y.a⟩
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, h1⟩ | ⟨ha, hb, h1⟩
  · exact nonnegQS2_mul_half ha hb hy
  · rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, h2⟩ | ⟨hc, hd, h2⟩
    · have h := nonnegQS2_mul_half hc hd (Or.inr (Or.inl ⟨ha, hb, h1⟩))
      rwa [OrderedField.mul_comm y.a x.a, OrderedField.mul_comm y.b x.b,
           OrderedField.mul_comm y.a x.b, OrderedField.mul_comm y.b x.a,
           OrderedField.add_comm (x.b * y.a)] at h
    · have hna_p : 0 < x.a := pos_a_of_neg_b ha hb h1
      have hnc_p : 0 < y.a := pos_a_of_neg_b hc hd h2
      have hnb_p : 0 < -x.b := neg_pos_of_neg hb
      have hnd_p : 0 < -y.b := neg_pos_of_neg hd
      have h1' : twoQ * (x.b * x.b) < x.a * x.a := two_mul_sq_lt_sq_of (ne_of_lt hb) h1
      have h2' : twoQ * (y.b * y.b) < y.a * y.a := two_mul_sq_lt_sq_of (ne_of_lt hd) h2
      have hpos_a : 0 ≤ x.a * y.a + twoQ * (x.b * y.b) :=
        add_nonneg (OrderedField.mul_nonneg ha hc) (OrderedField.mul_nonneg (le_of_lt zero_lt_two) (by
          rw [← neg_mul_neg]; exact OrderedField.mul_nonneg (le_of_lt hnb_p) (le_of_lt hnd_p)))
      have hneg_b : x.a * y.b + x.b * y.a < 0 := by
        have e1 : x.a * y.b < 0 := by
          have := neg_neg_of_pos (mul_pos hna_p hnd_p)
          rwa [← mul_neg, neg_neg] at this
        have e2 : x.b * y.a < 0 := by
          have := neg_neg_of_pos (mul_pos hnb_p hnc_p)
          rwa [← neg_mul, neg_neg] at this
        exact add_neg_Q e1 e2
      refine Or.inr (Or.inl ⟨hpos_a, hneg_b, ?_⟩)
      have hnorm : 0 ≤ normQS2 (x * y) := by
        rw [normQS2_mul]
        exact OrderedField.mul_nonneg (sub_nonneg_of_le h1) (sub_nonneg_of_le h2)
      change 0 ≤ (x.a * y.a + twoQ * (x.b * y.b)) * (x.a * y.a + twoQ * (x.b * y.b))
               - twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)) at hnorm
      have hsub := add_le_add_right hnorm (twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)))
      rwa [OrderedField.zero_add, sub_add_cancel] at hsub
    · have hna_p : 0 < x.a := pos_a_of_neg_b ha hb h1
      have hnd_p : 0 < y.b := pos_d_of_neg_c hc hd h2
      have hnb_p : 0 < -x.b := neg_pos_of_neg hb
      have hnc_p : 0 < -y.a := neg_pos_of_neg hc
      have hpos_b : 0 ≤ x.a * y.b + x.b * y.a := by
        have e1 : 0 < x.a * y.b := mul_pos hna_p hnd_p
        have e2 : 0 < x.b * y.a := by
          have := mul_pos hnb_p hnc_p; rwa [neg_mul_neg] at this
        exact le_of_lt (add_pos e1 e2)
      by_cases hpa : (0 : Q) ≤ x.a * y.a + twoQ * (x.b * y.b)
      · exact Or.inl ⟨hpa, hpos_b⟩
      · have hna_b : x.a * y.a + twoQ * (x.b * y.b) < 0 := lt_of_not_le hpa
        refine Or.inr (Or.inr ⟨hna_b, hpos_b, ?_⟩)
        have hnorm : normQS2 (x * y) ≤ 0 := by
          rw [normQS2_mul]
          have hx_nn : 0 ≤ normQS2 x := sub_nonneg_of_le h1
          have hy_np : normQS2 y ≤ 0 := by
            unfold normQS2; rw [sub_eq_add_neg]
            have t := add_le_add_right h2 (-(twoQ * (y.b * y.b)))
            rwa [add_right_neg] at t
          have := OrderedField.mul_nonneg hx_nn (by have := neg_le_neg hy_np; rwa [neg_zero] at this)
          rw [mul_neg] at this
          have t := neg_le_neg this; rwa [neg_neg, neg_zero] at t
        change (x.a * y.a + twoQ * (x.b * y.b)) * (x.a * y.a + twoQ * (x.b * y.b))
               - twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)) ≤ 0 at hnorm
        have hsub := add_le_add_right hnorm (twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)))
        rwa [OrderedField.zero_add, sub_add_cancel] at hsub
  · rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, h2⟩ | ⟨hc, hd, h2⟩
    · have h := nonnegQS2_mul_half hc hd (Or.inr (Or.inr ⟨ha, hb, h1⟩))
      rwa [OrderedField.mul_comm y.a x.a, OrderedField.mul_comm y.b x.b,
           OrderedField.mul_comm y.a x.b, OrderedField.mul_comm y.b x.a,
           OrderedField.add_comm (x.b * y.a)] at h
    · have hnb_p : 0 < x.b := pos_d_of_neg_c ha hb h1
      have hnc_p : 0 < y.a := pos_a_of_neg_b hc hd h2
      have hna_p : 0 < -x.a := neg_pos_of_neg ha
      have hnd_p : 0 < -y.b := neg_pos_of_neg hd
      have hpos_b : 0 ≤ x.a * y.b + x.b * y.a := by
        have e1 : 0 < x.a * y.b := by have := mul_pos hna_p hnd_p; rwa [neg_mul_neg] at this
        have e2 : 0 < x.b * y.a := mul_pos hnb_p hnc_p
        exact le_of_lt (add_pos e1 e2)
      by_cases hpa : (0 : Q) ≤ x.a * y.a + twoQ * (x.b * y.b)
      · exact Or.inl ⟨hpa, hpos_b⟩
      · have hna_b : x.a * y.a + twoQ * (x.b * y.b) < 0 := lt_of_not_le hpa
        refine Or.inr (Or.inr ⟨hna_b, hpos_b, ?_⟩)
        have hnorm : normQS2 (x * y) ≤ 0 := by
          rw [normQS2_mul]
          have hx_np : normQS2 x ≤ 0 := by
            unfold normQS2; rw [sub_eq_add_neg]
            have t := add_le_add_right h1 (-(twoQ * (x.b * x.b)))
            rwa [add_right_neg] at t
          have hy_nn : 0 ≤ normQS2 y := sub_nonneg_of_le h2
          have := OrderedField.mul_nonneg (by have := neg_le_neg hx_np; rwa [neg_zero] at this) hy_nn
          rw [neg_mul] at this
          have t := neg_le_neg this; rwa [neg_neg, neg_zero] at t
        change (x.a * y.a + twoQ * (x.b * y.b)) * (x.a * y.a + twoQ * (x.b * y.b))
               - twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)) ≤ 0 at hnorm
        have hsub := add_le_add_right hnorm (twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)))
        rwa [OrderedField.zero_add, sub_add_cancel] at hsub
    · have hna_p : 0 < -x.a := neg_pos_of_neg ha
      have hnc_p : 0 < -y.a := neg_pos_of_neg hc
      have hpos_a : 0 ≤ x.a * y.a + twoQ * (x.b * y.b) := by
        have e1 : 0 < x.a * y.a := by have := mul_pos hna_p hnc_p; rwa [neg_mul_neg] at this
        have e2 : 0 ≤ twoQ * (x.b * y.b) :=
          OrderedField.mul_nonneg (le_of_lt zero_lt_two) (OrderedField.mul_nonneg hb hd)
        exact le_of_lt (add_pos_of_pos_of_nonneg e1 e2)
      have hneg_b : x.a * y.b + x.b * y.a < 0 := by
        have e1 : x.a * y.b ≤ 0 := by
          have := OrderedField.mul_nonneg (le_of_lt hna_p) hd
          have := neg_le_neg this; rwa [neg_zero, ← neg_mul, neg_neg] at this
        have hnb_p : 0 < x.b := pos_d_of_neg_c ha hb h1
        have hlt2 : x.b * y.a < 0 := by
          have := neg_neg_of_pos (mul_pos hnb_p hnc_p)
          rwa [← mul_neg, neg_neg] at this
        have h := add_lt_add_left hlt2 (x.a * y.b)
        rw [add_zero] at h
        exact lt_of_lt_of_le h e1
      refine Or.inr (Or.inl ⟨hpos_a, hneg_b, ?_⟩)
      have hnorm : 0 ≤ normQS2 (x * y) := by
        rw [normQS2_mul]
        have hx_np : normQS2 x ≤ 0 := by
          unfold normQS2; rw [sub_eq_add_neg]
          have t := add_le_add_right h1 (-(twoQ * (x.b * x.b)))
          rwa [add_right_neg] at t
        have hy_np : normQS2 y ≤ 0 := by
          unfold normQS2; rw [sub_eq_add_neg]
          have t := add_le_add_right h2 (-(twoQ * (y.b * y.b)))
          rwa [add_right_neg] at t
        have := OrderedField.mul_nonneg (by have := neg_le_neg hx_np; rwa [neg_zero] at this)
                                        (by have := neg_le_neg hy_np; rwa [neg_zero] at this)
        rwa [neg_mul_neg] at this
      change 0 ≤ (x.a * y.a + twoQ * (x.b * y.b)) * (x.a * y.a + twoQ * (x.b * y.b))
               - twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)) at hnorm
      have hsub := add_le_add_right hnorm (twoQ * ((x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)))
      rwa [OrderedField.zero_add, sub_add_cancel] at hsub

instance : LE QSqrt2 := ⟨fun x y => nonnegQS2 (y + (-x))⟩
instance : LT QSqrt2 := ⟨fun x y => x ≤ y ∧ ¬ (y ≤ x)⟩

noncomputable instance : OrderedField QSqrt2 where
  inv := invQS2
  add_assoc := fun x y z => QSqrt2.ext (OrderedField.add_assoc _ _ _) (OrderedField.add_assoc _ _ _)
  add_comm := fun x y => QSqrt2.ext (OrderedField.add_comm _ _) (OrderedField.add_comm _ _)
  zero_add := fun x => QSqrt2.ext (OrderedField.zero_add _) (OrderedField.zero_add _)
  add_left_neg := fun x => QSqrt2.ext (OrderedField.add_left_neg _) (OrderedField.add_left_neg _)
  mul_assoc := fun x y z => by
    apply QSqrt2.ext
    · change (x.a * y.a + twoQ * (x.b * y.b)) * z.a + twoQ * ((x.a * y.b + x.b * y.a) * z.b)
           = x.a * (y.a * z.a + twoQ * (y.b * z.b)) + twoQ * (x.b * (y.a * z.b + y.b * z.a))
      simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
    · change (x.a * y.a + twoQ * (x.b * y.b)) * z.b + (x.a * y.b + x.b * y.a) * z.a
           = x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + twoQ * (y.b * z.b))
      simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
  mul_comm := fun x y => by
    apply QSqrt2.ext
    · change x.a * y.a + twoQ * (x.b * y.b) = y.a * x.a + twoQ * (y.b * x.b)
      rw [OrderedField.mul_comm x.a y.a, OrderedField.mul_comm x.b y.b]
    · change x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a
      rw [OrderedField.mul_comm x.a y.b, OrderedField.mul_comm x.b y.a, OrderedField.add_comm]
  one_mul := fun x => by
    apply QSqrt2.ext
    · change 1 * x.a + twoQ * (0 * x.b) = x.a
      rw [OrderedField.one_mul, zero_mul, mul_zero, add_zero]
    · change 1 * x.b + 0 * x.a = x.b
      rw [OrderedField.one_mul, zero_mul, add_zero]
  left_distrib := fun x y z => by
    apply QSqrt2.ext
    · change x.a * (y.a + z.a) + twoQ * (x.b * (y.b + z.b))
           = (x.a * y.a + twoQ * (x.b * y.b)) + (x.a * z.a + twoQ * (x.b * z.b))
      simp only [OrderedField.left_distrib]; ac_rfl
    · change x.a * (y.b + z.b) + x.b * (y.a + z.a)
           = (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a)
      simp only [OrderedField.left_distrib]; ac_rfl
  mul_inv_cancel := fun x hx => by
    unfold invQS2
    letI := Classical.propDecidable
    have hd : normQS2 x ≠ 0 := fun hz => hx ((normQS2_eq_zero_iff x).mp hz)
    simp only [hd, ↓reduceIte]
    apply QSqrt2.ext
    · change x.a * (x.a / normQS2 x) + twoQ * (x.b * ((-x.b) / normQS2 x)) = 1
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have e1 : x.a * (x.a * OrderedField.inv (normQS2 x))
              + twoQ * (x.b * (-x.b * OrderedField.inv (normQS2 x)))
              = (x.a * x.a + -(twoQ * (x.b * x.b))) * OrderedField.inv (normQS2 x) := by
        calc x.a * (x.a * OrderedField.inv (normQS2 x)) + twoQ * (x.b * (-x.b * OrderedField.inv (normQS2 x)))
            = (x.a * x.a) * OrderedField.inv (normQS2 x) + (twoQ * (x.b * (-x.b))) * OrderedField.inv (normQS2 x) := by ac_rfl
          _ = (x.a * x.a) * OrderedField.inv (normQS2 x) + (-(twoQ * (x.b * x.b))) * OrderedField.inv (normQS2 x) := by
              rw [mul_neg, mul_neg]
          _ = (x.a * x.a + -(twoQ * (x.b * x.b))) * OrderedField.inv (normQS2 x) := by rw [← right_distrib]
      rw [e1]
      exact OrderedField.mul_inv_cancel (normQS2 x) hd
    · change x.a * ((-x.b) / normQS2 x) + x.b * (x.a / normQS2 x) = 0
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have e2 : x.a * (-x.b * OrderedField.inv (normQS2 x)) + x.b * (x.a * OrderedField.inv (normQS2 x))
              = (-(x.a * x.b) + x.a * x.b) * OrderedField.inv (normQS2 x) := by
        calc x.a * (-x.b * OrderedField.inv (normQS2 x)) + x.b * (x.a * OrderedField.inv (normQS2 x))
            = (x.a * (-x.b)) * OrderedField.inv (normQS2 x) + (x.a * x.b) * OrderedField.inv (normQS2 x) := by ac_rfl
          _ = (-(x.a * x.b)) * OrderedField.inv (normQS2 x) + (x.a * x.b) * OrderedField.inv (normQS2 x) := by
              rw [mul_neg]
          _ = (-(x.a * x.b) + x.a * x.b) * OrderedField.inv (normQS2 x) := by rw [← right_distrib]
      rw [e2, OrderedField.add_left_neg, zero_mul]
  zero_ne_one := fun h => OrderedField.zero_ne_one (congrArg QSqrt2.a h)
  le_refl := fun x => by
    change nonnegQS2 (x + (-x))
    have h0 : x + (-x) = (0 : QSqrt2) := by
      apply QSqrt2.ext <;> change _ + -_ = 0 <;> exact add_right_neg _
    rw [h0]; exact nonnegQS2_zero
  le_trans := fun {x y z} hxy hyz => by
    change nonnegQS2 (y + (-x)) at hxy
    change nonnegQS2 (z + (-y)) at hyz
    change nonnegQS2 (z + (-x))
    have heq : z + (-x) = (z + (-y)) + (y + (-x)) := by
      apply QSqrt2.ext
      · change z.a + (-x.a) = (z.a + (-y.a)) + (y.a + (-x.a))
        calc z.a + (-x.a) = z.a + 0 + (-x.a) := by rw [add_zero]
          _ = z.a + (-y.a + y.a) + (-x.a) := by rw [OrderedField.add_left_neg]
          _ = (z.a + (-y.a)) + (y.a + (-x.a)) := by ac_rfl
      · change z.b + (-x.b) = (z.b + (-y.b)) + (y.b + (-x.b))
        calc z.b + (-x.b) = z.b + 0 + (-x.b) := by rw [add_zero]
          _ = z.b + (-y.b + y.b) + (-x.b) := by rw [OrderedField.add_left_neg]
          _ = (z.b + (-y.b)) + (y.b + (-x.b)) := by ac_rfl
    rw [heq]; exact nonnegQS2_add hyz hxy
  le_antisymm := fun {x y} hxy hyx => by
    change nonnegQS2 (y + (-x)) at hxy
    change nonnegQS2 (x + (-y)) at hyx
    have hneg : -(y + (-x)) = x + (-y) := by
      apply QSqrt2.ext <;> change -(_ + -_) = _ + -_ <;>
        rw [neg_add, neg_neg, OrderedField.add_comm]
    rw [← hneg] at hyx
    have hz := nonnegQS2_neg_both hxy hyx
    apply QSqrt2.ext
    · have ha0 : y.a + (-x.a) = 0 := congrArg QSqrt2.a hz
      have := congrArg (· + x.a) ha0
      rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero, OrderedField.zero_add] at this
      exact this.symm
    · have hb0 : y.b + (-x.b) = 0 := congrArg QSqrt2.b hz
      have := congrArg (· + x.b) hb0
      rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero, OrderedField.zero_add] at this
      exact this.symm
  le_total := fun x y => by
    change nonnegQS2 (y + (-x)) ∨ nonnegQS2 (x + (-y))
    have hneg : -(y + (-x)) = x + (-y) := by
      apply QSqrt2.ext <;> change -(_ + -_) = _ + -_ <;>
        rw [neg_add, neg_neg, OrderedField.add_comm]
    rw [← hneg]; exact nonnegQS2_total (y + (-x))
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun a b c hab => by
    change nonnegQS2 (b + (-a)) at hab
    change nonnegQS2 ((c + b) + (-(c + a)))
    have heq : (c + b) + (-(c + a)) = b + (-a) := by
      apply QSqrt2.ext
      · change (c.a + b.a) + (-(c.a + a.a)) = b.a + (-a.a)
        rw [neg_add]; calc (c.a + b.a) + (-c.a + -a.a) = (c.a + -c.a) + (b.a + -a.a) := by ac_rfl
          _ = 0 + (b.a + -a.a) := by rw [add_right_neg]
          _ = b.a + -a.a := OrderedField.zero_add _
      · change (c.b + b.b) + (-(c.b + a.b)) = b.b + (-a.b)
        rw [neg_add]; calc (c.b + b.b) + (-c.b + -a.b) = (c.b + -c.b) + (b.b + -a.b) := by ac_rfl
          _ = 0 + (b.b + -a.b) := by rw [add_right_neg]
          _ = b.b + -a.b := OrderedField.zero_add _
    rwa [heq]
  mul_nonneg := fun {x y} hx hy => by
    change nonnegQS2 (x + (-0)) at hx
    change nonnegQS2 (y + (-0)) at hy
    change nonnegQS2 (x * y + (-0))
    have h0 : (-0 : QSqrt2) = 0 := QSqrt2.ext neg_zero neg_zero
    have hz : ∀ u : QSqrt2, u + (0 : QSqrt2) = u := fun u => QSqrt2.ext (add_zero _) (add_zero _)
    rw [h0, hz] at hx hy ⊢
    exact nonnegQS2_mul hx hy

/-- Concrete `HyperbolicField QSqrt2` and `SpectralModel QSqrt2` instances over `Q(sqrt 2)`. -/
@[instance_reducible]
noncomputable def instHyperbolicFieldQSqrt2 : HyperbolicField QSqrt2 := instHyperbolicFieldAlg QSqrt2
noncomputable def toySpectralModelQSqrt2 : @SpectralModel QSqrt2 instHyperbolicFieldQSqrt2 :=
  toySpectralModelAlg QSqrt2

/-- Concrete non-vacuity proof: `HyperbolicField QSqrt2` and `SpectralModel QSqrt2`
    are jointly inhabited over `Q(sqrt 2)` with zero unproved axioms. -/
theorem hyperbolic_spectral_model_QSqrt2_nonempty :
    Nonempty (Σ (hH : HyperbolicField QSqrt2), @SpectralModel QSqrt2 hH) :=
  ⟨⟨instHyperbolicFieldQSqrt2, toySpectralModelQSqrt2⟩⟩

/-- In `QSqrt2 = Q(sqrt 2)`, `r_zero = 1 / sqrt(2) = sqrt(2) / 2` satisfies `0 < r_zero`,
    `shAlg r_zero = 1`, `chAlg r_zero^2 = 2`, and `toySpectralModelQSqrt2.omega2 r_zero = 0`,
    directly resolving the `shQ^2 = 1` obstruction in `ExactRat.Q`. -/
theorem QSqrt2_omega2_zero_witness :
    ∃ r_zero : QSqrt2, 0 < r_zero ∧ @SpectralModel.omega2 QSqrt2 instHyperbolicFieldQSqrt2 toySpectralModelQSqrt2 r_zero = 0 := by
  letI : HyperbolicField QSqrt2 := instHyperbolicFieldQSqrt2
  let halfQ : Q := 1 / twoQ
  let r_zero : QSqrt2 := ⟨0, halfQ⟩
  have h2q : (0 : Q) < twoQ := zero_lt_two
  have hhalf_pos : (0 : Q) < halfQ := div_pos zero_lt_one h2q
  have hr_pos : (0 : QSqrt2) < r_zero := by
    refine ⟨?_, ?_⟩
    · change nonnegQS2 (r_zero + (-0))
      have h0 : (-0 : QSqrt2) = 0 := QSqrt2.ext neg_zero neg_zero
      rw [h0]
      exact Or.inl ⟨OrderedField.le_refl 0, le_of_lt hhalf_pos⟩
    · intro hle
      change nonnegQS2 (0 + (-r_zero)) at hle
      have hn : 0 + (-r_zero) = ⟨0, -halfQ⟩ := by
        apply QSqrt2.ext
        · change (0 : Q) + (-0 : Q) = 0; rw [neg_zero, add_zero]
        · change (0 : Q) + (-halfQ) = -halfQ; exact OrderedField.zero_add _
      rw [hn] at hle
      have hneg : -halfQ < 0 := neg_neg_of_pos hhalf_pos
      rcases hle with ⟨_, hb⟩ | ⟨_, _, h1⟩ | ⟨ha, _, _⟩
      · exact absurd (lt_of_lt_of_le hneg hb) (lt_irrefl (0 : Q))
      · rw [zero_mul] at h1
        have hp : 0 < twoQ * ((-halfQ) * (-halfQ)) := mul_pos h2q (by
          have := mul_pos hhalf_pos hhalf_pos; rwa [← neg_mul_neg] at this)
        exact absurd h1 (not_le_of_gt hp)
      · exact lt_irrefl (0 : Q) ha
  have htwo_half : twoQ * halfQ = 1 := by
    unfold halfQ
    rw [OrderedField.mul_comm]
    exact div_mul_cancel (ne_of_gt h2q)
  have hsh_one : shAlg r_zero = 1 := by
    unfold shAlg
    rw [absAlg_of_nonneg (le_of_lt hr_pos)]
    have hnum_den : (1 + 1) * r_zero * (1 + r_zero) = 1 + (1 + 1) * r_zero := by
      have h2r : (1 + 1) * r_zero = ⟨0, 1⟩ := by
        apply QSqrt2.ext
        · change (1 + 1) * (0 : Q) + twoQ * (0 * halfQ) = 0
          rw [mul_zero, zero_mul, mul_zero, add_zero]
        · change (1 + 1) * halfQ + 0 * 0 = 1
          rw [mul_zero, add_zero]; exact htwo_half
      have hsq_half : (⟨(0 : Q), (1 : Q)⟩ : QSqrt2) * r_zero = ⟨1, 0⟩ := by
        apply QSqrt2.ext
        · change 0 * 0 + twoQ * (1 * halfQ) = 1
          rw [zero_mul, OrderedField.zero_add, OrderedField.one_mul]; exact htwo_half
        · change 0 * halfQ + 1 * 0 = 0
          rw [zero_mul, mul_zero, add_zero]
      rw [h2r, OrderedField.left_distrib, mul_one, hsq_half]
      change ⟨0, 1⟩ + (1 : QSqrt2) = (1 : QSqrt2) + ⟨0, 1⟩
      exact OrderedField.add_comm _ _
    have hden_ne : (1 : QSqrt2) + (1 + 1) * r_zero ≠ 0 := by
      rw [← absAlg_of_nonneg (le_of_lt hr_pos)]
      exact denAlg_ne_zero r_zero
    rw [hnum_den]
    exact div_self hden_ne
  refine ⟨r_zero, hr_pos, ?_⟩
  change V_1 (R := QSqrt2) r_zero 0 = 0
  unfold V_1 Q_1
  have hS : S (R := QSqrt2) r_zero = 1 := by
    unfold S
    change shAlg r_zero * shAlg r_zero = 1
    rw [hsh_one, mul_one]
  have hC : C (R := QSqrt2) 0 = 1 := by
    unfold C
    change chAlg (0 : QSqrt2) * chAlg (0 : QSqrt2) = 1
    have hc0 : chAlg (0 : QSqrt2) = 1 := instHyperbolicFieldQSqrt2.ch_zero
    rw [hc0, mul_one]
  rw [hS, hC, mul_one, OrderedField.one_mul]
  have h2ne : (1 : QSqrt2) + 1 ≠ 0 := ne_of_gt (zero_lt_two (R := QSqrt2))
  unfold two
  rw [← neg_div_alg, div_self h2ne, add_right_neg]

end ConsistencyWitness

end DsgHalfHarmonic
