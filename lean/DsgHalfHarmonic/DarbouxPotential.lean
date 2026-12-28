import DsgHalfHarmonic.HyperbolicCalculus

/-!
# DsgHalfHarmonic.DarbouxPotential

Exact algebraic and differential identities for the double sine-Gordon kink
fluctuation operator `L_{0,R} = -d_x^2 + U_R(x)` and its Darboux (SUSY)
partner `L_{1,R} = -d_x^2 + 1 + Q_{1,R}(x)`:
  - Equivalence `U_1711 = U_R` (Gani et al. arXiv:1711.01918 Eq. 34 and
    Chen-Li-Yang arXiv:2611.13279 Sec. 10).
  - Exact `R = 0` sine-Gordon reduction `U_0(x) = 1 - 2 sech^2(x)`, `Q_{1,0}(x) = 0`.
  - Exact derivative of superpotential `W_R(x) = tanh(x) * (S - cosh^2 x) / (S + cosh^2 x)`.
  - Exact operator factorizations `L_{0,R} = A_R^* A_R` and `L_{1,R} = A_R A_R^*`.
  - Positive translation zero mode `phi_R'(x) > 0` annihilated by `A_R`.
-/

namespace DsgHalfHarmonic

section PotentialAlgebra

variable {R : Type} [HyperbolicField R]

def two : R := 1 + 1
def three : R := two + 1
def four : R := two * two
def eight : R := two * four

theorem two_pos : (0 : R) < two := zero_lt_two
theorem four_pos : (0 : R) < four := zero_lt_four
theorem eight_pos : (0 : R) < eight := mul_pos two_pos four_pos

theorem two_ne_zero : (two : R) ≠ 0 := ne_of_gt two_pos
theorem four_ne_zero : (four : R) ≠ 0 := ne_of_gt four_pos

theorem neg_div (a b : R) : -(a / b) = (-a) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

theorem div_mul_cancel_left {a b : R} (ha : a ≠ 0) : (a * b) / a = b := by
  rw [OrderedField.mul_comm a b, mul_div_cancel ha]

theorem inv_ne_zero {a : R} (ha : a ≠ 0) : OrderedField.inv a ≠ 0 := by
  intro hz
  have h1 := OrderedField.mul_inv_cancel a ha
  rw [hz, mul_zero] at h1
  exact OrderedField.zero_ne_one h1

theorem inv_inv_eq {a : R} (ha : a ≠ 0) : OrderedField.inv (OrderedField.inv a) = a := by
  have hi : OrderedField.inv a ≠ 0 := inv_ne_zero ha
  calc OrderedField.inv (OrderedField.inv a)
      = OrderedField.inv (OrderedField.inv a) * (OrderedField.inv a * a) := by
          rw [inv_mul_cancel ha, mul_one]
    _ = (OrderedField.inv (OrderedField.inv a) * OrderedField.inv a) * a := by
          rw [OrderedField.mul_assoc]
    _ = 1 * a := by rw [inv_mul_cancel hi]
    _ = a := OrderedField.one_mul a

theorem div_mul_inv_cancel {a b c : R} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / (c / b) = a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_mul_inv hc (inv_ne_zero hb),
      inv_inv_eq hb]
  calc (a * OrderedField.inv b) * (OrderedField.inv c * b)
      = a * (OrderedField.inv b * b) * OrderedField.inv c := by ac_rfl
    _ = a * 1 * OrderedField.inv c := by rw [inv_mul_cancel hb]
    _ = a * OrderedField.inv c := by rw [mul_one]

theorem mul_div_assoc' (a b c : R) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, OrderedField.mul_assoc]

theorem div_mul_assoc' (a b c : R) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

theorem div_expand_right {a b c : R} (hb : b ≠ 0) (hc : c ≠ 0) : a / b = (a * c) / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_mul_inv hb hc]
  calc a * OrderedField.inv b
      = a * ((c * OrderedField.inv c) * OrderedField.inv b) := by
          rw [OrderedField.mul_inv_cancel c hc, OrderedField.one_mul]
    _ = (a * c) * (OrderedField.inv b * OrderedField.inv c) := by
          rw [OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv c) (OrderedField.inv b),
              ← OrderedField.mul_assoc]

theorem div_expand_left {a b c : R} (hb : b ≠ 0) (hc : c ≠ 0) : a / b = (c * a) / (c * b) := by
  rw [OrderedField.mul_comm c a, OrderedField.mul_comm c b]
  exact div_expand_right hb hc

theorem zero_div (b : R) : (0 : R) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rwa [sub_add_cancel, OrderedField.zero_add] at h1

private theorem div_congr_num {a c b : R} (h : a = c) : a / b = c / b := by rw [h]

def S (r : R) : R := sh r * sh r
def C (x : R) : R := ch x * ch x

theorem S_nonneg (r : R) : 0 ≤ S r := sh_sq_nonneg r
theorem S_pos {r : R} (hr : 0 < r) : 0 < S r := sh_sq_pos hr
theorem C_pos (x : R) : 0 < C x := ch_sq_pos x
theorem C_ne_zero (x : R) : C x ≠ 0 := ne_of_gt (C_pos x)
theorem C_ge_one (x : R) : (1 : R) ≤ C x := ch_sq_ge_one x
theorem C_eq_one_add_sh_sq (x : R) : C x = 1 + sh x * sh x := ch_sq_eq_one_add_sh_sq x

theorem S_zero : S (0 : R) = 0 := by
  unfold S; change HyperbolicField.sh 0 * HyperbolicField.sh 0 = 0
  rw [HyperbolicField.sh_zero, mul_zero]

theorem S_plus_C_pos (r x : R) : 0 < S r + C x :=
  add_pos_of_nonneg_of_pos (S_nonneg r) (C_pos x)

theorem S_plus_C_ne_zero (r x : R) : S r + C x ≠ 0 :=
  ne_of_gt (S_plus_C_pos r x)

theorem S_plus_C_sq_pos (r x : R) : 0 < (S r + C x) * (S r + C x) :=
  mul_pos (S_plus_C_pos r x) (S_plus_C_pos r x)

theorem S_plus_C_sq_ne_zero (r x : R) : (S r + C x) * (S r + C x) ≠ 0 :=
  ne_of_gt (S_plus_C_sq_pos r x)

/-- Potential `U_R(x)` from Gani, Kudryavtsev, and Lizunova (arXiv:1711.01918 Eq. 34). -/
def U_1711 (r x : R) : R :=
  let den := 1 + sech2 r * (sh x * sh x)
  (eight * (th r * th r)) / (den * den)
    + (two * (three - four * C r)) / (C r * den) + 1

/-- Simplified `S = sinh^2 R` potential `U_R(x)` (arXiv:2611.13279). -/
def U_R (r x : R) : R :=
  1 - two / (S r + C x) - (eight * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x))

/-- Superpotential `W_R(x) = phi_R''(x) / phi_R'(x) = tanh(x) * (S - cosh^2 x) / (S + cosh^2 x)`. -/
def W_R (r x : R) : R :=
  th x * ((S r - C x) / (S r + C x))

/-- Pointwise derivative `W_R'(x)`. -/
def W_R_deriv (r x : R) : R :=
  sech2 x * ((S r - C x) / (S r + C x))
    - (four * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x))

/-- Darboux partner perturbation `Q_{1,R}(x) = -2 * S / (cosh^2 x * (S + cosh^2 x))`. -/
def Q_1 (r x : R) : R :=
  -(two * S r) / (C x * (S r + C x))

/-- Full Darboux partner potential `V_{1,R}(x) = 1 + Q_{1,R}(x)`. -/
def V_1 (r x : R) : R := 1 + Q_1 r x

/-- Kink derivative (translational zero mode) `phi_R'(x) = 4 * cosh R * cosh x / (S + cosh^2 x)`. -/
def phi_deriv (r x : R) : R :=
  (four * ch r * ch x) / (S r + C x)

/-- Second derivative `phi_R''(x)` of the kink profile. -/
def phi_second_deriv (r x : R) : R :=
  (four * ch r * sh x * (S r - C x)) / ((S r + C x) * (S r + C x))

theorem phi_deriv_pos (r x : R) : 0 < phi_deriv r x :=
  div_pos (mul_pos (mul_pos four_pos (ch_pos r)) (ch_pos x)) (S_plus_C_pos r x)

/-- Denominator identity `1 + sech^2(R) * sinh^2(x) = (S + cosh^2(x)) / cosh^2(R)`. -/
theorem one_add_sech2_sh_sq (r x : R) :
    1 + sech2 r * (sh x * sh x) = (S r + C x) / C r := by
  unfold sech2 S C
  have hcr : ch r * ch r ≠ 0 := C_ne_zero r
  have hc1 : ch r * ch r = 1 + sh r * sh r := C_eq_one_add_sh_sq r
  have hx1 : ch x * ch x = 1 + sh x * sh x := C_eq_one_add_sh_sq x
  calc 1 + (1 / (ch r * ch r)) * (sh x * sh x)
      = (ch r * ch r) / (ch r * ch r) + (sh x * sh x) / (ch r * ch r) := by
          rw [div_self hcr, div_eq_mul_inv, div_eq_mul_inv, OrderedField.one_mul,
              OrderedField.mul_comm (OrderedField.inv (ch r * ch r))]
    _ = ((1 + sh r * sh r) + sh x * sh x) / (ch r * ch r) := by
          rw [div_add_div_same, hc1]
    _ = (sh r * sh r + (1 + sh x * sh x)) / (ch r * ch r) := by
          rw [OrderedField.add_comm 1 (sh r * sh r), OrderedField.add_assoc]
    _ = (sh r * sh r + ch x * ch x) / (ch r * ch r) := by rw [← hx1]

/-- Exact equivalence `U_1711 R x = U_R R x` for all `R, x`. -/
theorem U_1711_eq_U_R (r x : R) : U_1711 r x = U_R r x := by
  unfold U_1711 U_R
  dsimp only
  have hcr : C r ≠ 0 := C_ne_zero r
  have hcr2 : C r * C r ≠ 0 := mul_ne_zero hcr hcr
  have hsc : S r + C x ≠ 0 := S_plus_C_ne_zero r x
  have hsc2 : (S r + C x) * (S r + C x) ≠ 0 := S_plus_C_sq_ne_zero r x
  rw [one_add_sech2_sh_sq r x]
  have hth2 : th r * th r = S r / C r := by
    unfold th S C
    rw [div_mul_div (ch_ne_zero r) (ch_ne_zero r)]
  have hden2 : ((S r + C x) / C r) * ((S r + C x) / C r) = ((S r + C x) * (S r + C x)) / (C r * C r) :=
    div_mul_div hcr hcr
  have term1 : (eight * (th r * th r)) / (((S r + C x) / C r) * ((S r + C x) / C r))
      = (eight * S r * C r) / ((S r + C x) * (S r + C x)) := by
    rw [hth2, hden2, mul_div_assoc', div_expand_right hcr hcr, OrderedField.mul_assoc eight (S r) (C r)]
    exact div_mul_inv_cancel hcr2 hsc2
  have hcr_den : C r * ((S r + C x) / C r) = S r + C x := by
    rw [OrderedField.mul_comm, div_mul_cancel hcr]
  rw [term1, hcr_den]
  have h2nd : (two * (three - four * C r)) / (S r + C x)
      = (two * (three - four * C r) * (S r + C x)) / ((S r + C x) * (S r + C x)) :=
    div_expand_right hsc hsc
  have h2nd_rhs : two / (S r + C x)
      = (two * (S r + C x)) / ((S r + C x) * (S r + C x)) :=
    div_expand_right hsc hsc
  rw [h2nd, h2nd_rhs, div_add_div_same, OrderedField.add_comm _ 1,
      sub_eq_add_neg 1, sub_eq_add_neg _ (eight * S r * (sh x * sh x) / _),
      OrderedField.add_assoc 1, neg_div, neg_div, div_add_div_same]
  congr 1
  apply div_congr_num
  have hcr_eq : C r = 1 + S r := C_eq_one_add_sh_sq r
  have hcx_eq : sh x * sh x = C x - 1 := by
    have h := C_eq_one_add_sh_sq x
    have h1 := congrArg (· - 1) h
    rw [OrderedField.add_comm 1 (sh x * sh x), add_sub_cancel] at h1
    exact h1.symm
  have e_sub : three - four * (1 + S r) = -(1 + four * S r) := by
    have h4 : (four : R) = three + 1 := by
      unfold four three two
      simp only [OrderedField.left_distrib, mul_one, OrderedField.add_assoc]
    calc three - four * (1 + S r)
        = three - (four + four * S r) := by rw [OrderedField.left_distrib, mul_one]
      _ = three - ((three + 1) + four * S r) := by rw [h4]
      _ = (three + -three) + (-1 + -(four * S r)) := by
            rw [sub_eq_add_neg, neg_add, neg_add]; ac_rfl
      _ = 0 + -(1 + four * S r) := by rw [add_right_neg, neg_add]
      _ = -(1 + four * S r) := OrderedField.zero_add _
  have e_two_four : two * four * S r = eight * S r := by rfl
  rw [hcr_eq, hcx_eq, e_sub]
  apply eq_of_sub_eq_zero
  calc (eight * S r * (1 + S r) + two * -(1 + four * S r) * (S r + C x))
        - (-(two * (S r + C x)) + -(eight * S r * (C x - 1)))
      = (eight * S r * (1 + S r) + eight * S r * (C x - 1))
        + (two * -(1 + four * S r) * (S r + C x) + two * (S r + C x)) := by
          rw [sub_eq_add_neg _ (-(two * (S r + C x)) + _),
              neg_add (-(two * (S r + C x))), neg_neg, neg_neg]; ac_rfl
    _ = eight * S r * ((1 + S r) + (C x - 1))
        + (two * -(1 + four * S r) + two) * (S r + C x) := by
          rw [← OrderedField.left_distrib (eight * S r), ← right_distrib]
    _ = eight * S r * (S r + C x) + (-(two * four * S r)) * (S r + C x) := by
          congr 1
          · congr 1
            calc (1 + S r) + (C x - 1) = (1 + -1) + (S r + C x) := by rw [sub_eq_add_neg]; ac_rfl
              _ = 0 + (S r + C x) := by rw [add_right_neg]
              _ = S r + C x := OrderedField.zero_add _
          · congr 1
            calc two * -(1 + four * S r) + two
                = -(two * (1 + four * S r)) + two := by rw [mul_neg]
              _ = -(two + two * (four * S r)) + two := by rw [OrderedField.left_distrib, mul_one]
              _ = (-two + two) + -(two * (four * S r)) := by rw [neg_add]; ac_rfl
              _ = 0 + -(two * four * S r) := by rw [OrderedField.add_left_neg, OrderedField.mul_assoc]
              _ = -(two * four * S r) := OrderedField.zero_add _
    _ = (eight * S r + -(eight * S r)) * (S r + C x) := by
          rw [← right_distrib, e_two_four]
    _ = 0 := by rw [add_right_neg, zero_mul]

/-- Exact sine-Gordon reduction at `R = 0`: `U_0(x) = 1 - 2 sech^2(x)` and `Q_{1,0}(x) = 0`. -/
theorem U_R_zero (x : R) : U_R (0 : R) x = 1 - two * sech2 x := by
  unfold U_R sech2 C
  rw [S_zero, OrderedField.zero_add, mul_zero, zero_mul, zero_div, sub_eq_add_neg, neg_zero, add_zero]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, OrderedField.one_mul, ← neg_mul]

theorem Q_1_zero (x : R) : Q_1 (0 : R) x = 0 := by
  unfold Q_1
  rw [S_zero, mul_zero, neg_zero, zero_div]

/-- Exact identity `(S + C)^2 - (S - C)^2 = 4 * S * C` for clearing squares in `W_R^2`. -/
private theorem sum_sq_sub_diff_sq (a b : R) :
    (a + b) * (a + b) - (a - b) * (a - b) = four * a * b := by
  unfold four two
  simp only [sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul,
             OrderedField.one_mul, mul_one]
  have eba : b * a = a * b := OrderedField.mul_comm b a
  calc (a * a + b * a + (a * b + b * b)) + (-(a * a) + b * a + (a * b + -(b * b)))
      = (a * a + -(a * a)) + (b * b + -(b * b)) + ((a * b + a * b) + (a * b + a * b)) := by
          rw [eba]; ac_rfl
    _ = 0 + 0 + ((a * b + a * b) + (a * b + a * b)) := by rw [add_right_neg, add_right_neg]
    _ = a * b + a * b + (a * b + a * b) := by rw [OrderedField.zero_add, OrderedField.zero_add]

/-- Core algebraic form of `W_R(r, x)^2`:
    `W_R(r, x)^2 = 1 - sech^2(x) - 4*S*sinh^2(x) / (S + cosh^2(x))^2`. -/
theorem W_R_sq_identity (r x : R) :
    W_R r x * W_R r x =
      1 - sech2 x - (four * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x)) := by
  unfold W_R
  have hsc : S r + C x ≠ 0 := S_plus_C_ne_zero r x
  have hsc2 : (S r + C x) * (S r + C x) ≠ 0 := S_plus_C_sq_ne_zero r x
  have hc : C x ≠ 0 := C_ne_zero x
  have hth : th x * th x = 1 - sech2 x := by
    have h := one_sub_th_sq x
    have h1 := congrArg (1 - ·) h
    have e1 : 1 - (1 - th x * th x) = th x * th x := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← OrderedField.add_assoc,
          add_right_neg, OrderedField.zero_add]
    rw [e1] at h1
    exact h1
  have hratio : ((S r - C x) / (S r + C x)) * ((S r - C x) / (S r + C x))
      = 1 - (four * S r * C x) / ((S r + C x) * (S r + C x)) := by
    rw [div_mul_div hsc hsc]
    have hsq := sum_sq_sub_diff_sq (S r) (C x)
    have heq : (S r - C x) * (S r - C x) = (S r + C x) * (S r + C x) - four * S r * C x := by
      apply eq_of_sub_eq_zero
      have h1 : (S r - C x) * (S r - C x) - ((S r + C x) * (S r + C x) - four * S r * C x)
          = -(((S r + C x) * (S r + C x) - (S r - C x) * (S r - C x)) - four * S r * C x) := by
        rw [sub_eq_add_neg ((S r - C x) * _), sub_eq_add_neg _ (four * S r * C x),
            sub_eq_add_neg _ (four * S r * C x),
            neg_add ((S r + C x) * _), neg_add ((S r + C x) * _ - _),
            sub_eq_add_neg ((S r + C x) * _), neg_add ((S r + C x) * _), neg_neg, neg_neg]
        ac_rfl
      rw [h1, hsq, sub_self, neg_zero]
    rw [heq, ← div_sub_div_same, div_self hsc2]
  calc (th x * ((S r - C x) / (S r + C x))) * (th x * ((S r - C x) / (S r + C x)))
      = (th x * th x) * (((S r - C x) / (S r + C x)) * ((S r - C x) / (S r + C x))) := by ac_rfl
    _ = (1 - sech2 x) * (1 - (four * S r * C x) / ((S r + C x) * (S r + C x))) := by rw [hth, hratio]
    _ = 1 - sech2 x - (1 - sech2 x) * ((four * S r * C x) / ((S r + C x) * (S r + C x))) := by
          rw [sub_eq_add_neg 1 ((four * S r * C x) / _), OrderedField.left_distrib, mul_one, mul_neg]
          rfl
    _ = 1 - sech2 x - (four * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x)) := by
          have hsh : C x - 1 = sh x * sh x := by
            have h := C_eq_one_add_sh_sq x
            have h1 := congrArg (· - 1) h
            rw [OrderedField.add_comm 1 (sh x * sh x), add_sub_cancel] at h1
            exact h1
          have h1s : (1 - sech2 x) * C x = sh x * sh x := by
            unfold sech2
            rw [sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_mul]
            change C x + -((1 / C x) * C x) = sh x * sh x
            rw [div_mul_cancel hc, ← hsh]; rfl
          have hterm : (1 - sech2 x) * ((four * S r * C x) / ((S r + C x) * (S r + C x)))
              = (four * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x)) := by
            rw [mul_div_assoc']
            apply div_congr_num
            calc (1 - sech2 x) * (four * S r * C x)
                = four * S r * ((1 - sech2 x) * C x) := by ac_rfl
              _ = four * S r * (sh x * sh x) := by rw [h1s]
          rw [hterm]

/-- Darboux partner potential identity: `W_R^2 - W_R' = 1 + Q_{1,R}`. -/
theorem W_R_sq_sub_deriv (r x : R) :
    W_R r x * W_R r x - W_R_deriv r x = V_1 r x := by
  rw [W_R_sq_identity]
  unfold W_R_deriv V_1 Q_1
  have hsc : S r + C x ≠ 0 := S_plus_C_ne_zero r x
  have hc : C x ≠ 0 := C_ne_zero x
  let tail := (four * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x))
  have hcancel : (1 - sech2 x - tail) - (sech2 x * ((S r - C x) / (S r + C x)) - tail)
      = 1 - sech2 x * (1 + (S r - C x) / (S r + C x)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
        OrderedField.left_distrib (sech2 x), mul_one]
    calc 1 + -sech2 x + -tail + (-(sech2 x * ((S r - C x) / (S r + C x))) + tail)
        = 1 + (-sech2 x + -(sech2 x * ((S r - C x) / (S r + C x)))) + (-tail + tail) := by ac_rfl
      _ = 1 + (-(sech2 x) + -(sech2 x * ((S r - C x) / (S r + C x)))) + 0 := by rw [OrderedField.add_left_neg]
      _ = 1 + -(sech2 x + sech2 x * ((S r - C x) / (S r + C x))) := by rw [add_zero, neg_add]
  rw [hcancel]
  have hsum : 1 + (S r - C x) / (S r + C x) = (two * S r) / (S r + C x) := by
    rw [← div_self hsc, div_add_div_same]
    apply div_congr_num
    unfold two
    calc (S r + C x) + (S r - C x) = (S r + S r) + (C x + -C x) := by rw [sub_eq_add_neg]; ac_rfl
      _ = (S r + S r) + 0 := by rw [add_right_neg]
      _ = (1 + 1) * S r := by rw [add_zero, right_distrib, OrderedField.one_mul]
  rw [hsum]
  unfold sech2
  change 1 - (1 / C x) * ((two * S r) / (S r + C x)) = 1 + -(two * S r) / (C x * (S r + C x))
  rw [div_mul_div hc hsc, OrderedField.one_mul, sub_eq_add_neg, neg_div]

/-- Darboux original potential identity: `W_R^2 + W_R' = U_R`. -/
theorem W_R_sq_add_deriv (r x : R) :
    W_R r x * W_R r x + W_R_deriv r x = U_R r x := by
  rw [W_R_sq_identity]
  unfold W_R_deriv U_R
  have hsc : S r + C x ≠ 0 := S_plus_C_ne_zero r x
  have hc : C x ≠ 0 := C_ne_zero x
  let tail4 := (four * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x))
  have htail8 : tail4 + tail4 = (eight * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x)) := by
    change (four * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x))
         + (four * S r * (sh x * sh x)) / ((S r + C x) * (S r + C x)) = _
    rw [div_add_div_same]
    apply div_congr_num
    unfold eight two
    rw [← OrderedField.one_mul (four * S r * (sh x * sh x)), ← right_distrib]
    ac_rfl
  have hcomb : (1 - sech2 x - tail4) + (sech2 x * ((S r - C x) / (S r + C x)) - tail4)
      = 1 - sech2 x * (1 - (S r - C x) / (S r + C x)) - (tail4 + tail4) := by
    simp only [sub_eq_add_neg, OrderedField.left_distrib, neg_add, neg_neg, mul_neg, mul_one]
    ac_rfl
  rw [hcomb, htail8]
  have hdiff : 1 - (S r - C x) / (S r + C x) = (two * C x) / (S r + C x) := by
    rw [← div_self hsc, div_sub_div_same]
    apply div_congr_num
    unfold two
    calc (S r + C x) - (S r - C x) = (S r + -S r) + (C x + C x) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      _ = 0 + (C x + C x) := by rw [add_right_neg]
      _ = (1 + 1) * C x := by rw [OrderedField.zero_add, right_distrib, OrderedField.one_mul]
  rw [hdiff]
  have hmain : sech2 x * (two * C x / (S r + C x)) = two / (S r + C x) := by
    unfold sech2
    change (1 / C x) * ((two * C x) / (S r + C x)) = two / (S r + C x)
    rw [div_mul_div hc hsc, OrderedField.one_mul, OrderedField.mul_comm two (C x)]
    exact (div_expand_left hsc hc).symm
  rw [hmain]

section DifferentialForm

variable [DiffOps R]

/-- Derivative of `th x = sh x / ch x` is `sech2 x`. -/
theorem th_hasDeriv : DiffOps.HasDeriv (th (R := R)) (sech2 (R := R)) := by
  have hd := DiffOps.hasDeriv_div (R := R) DiffOps.hasDeriv_sh DiffOps.hasDeriv_ch ch_ne_zero
  apply DiffOps.hasDeriv_congr (fun _ => rfl) _ hd
  intro x
  unfold sech2
  rw [HyperbolicField.ch_sq_sub_sh_sq x]

/-- Derivative of `C x = ch x * ch x` is `two * ch x * sh x`. -/
theorem C_hasDeriv : DiffOps.HasDeriv (C (R := R)) (fun x => two * ch x * sh x) := by
  have hd := DiffOps.hasDeriv_mul (R := R) DiffOps.hasDeriv_ch DiffOps.hasDeriv_ch
  apply DiffOps.hasDeriv_congr (fun _ => rfl) _ hd
  intro x
  unfold two
  rw [right_distrib (1 : R) 1, OrderedField.one_mul, right_distrib (ch x) (ch x)]
  change sh x * ch x + ch x * sh x = ch x * sh x + ch x * sh x
  rw [OrderedField.mul_comm (sh x) (ch x)]

/-- Derivative of `(S r - C x) / (S r + C x)` is `-4*S*ch*sh / (S + C)^2`. -/
theorem ratio_hasDeriv (r : R) :
    DiffOps.HasDeriv (fun x => (S r - C x) / (S r + C x))
      (fun x => -(four * S r * ch x * sh x) / ((S r + C x) * (S r + C x))) := by
  have h1' : DiffOps.HasDeriv (fun x => two * S r / (S r + C x) - 1)
      (fun x => (0 * (S r + C x) - (two * S r) * (two * ch x * sh x)) / ((S r + C x) * (S r + C x)) - 0) :=
    DiffOps.hasDeriv_sub
      (DiffOps.hasDeriv_div (DiffOps.hasDeriv_const (two * S r))
        (DiffOps.hasDeriv_congr (fun _ => rfl) (fun x => OrderedField.zero_add _)
          (DiffOps.hasDeriv_add (DiffOps.hasDeriv_const (S r)) (C_hasDeriv (R := R))))
        (S_plus_C_ne_zero r))
      (DiffOps.hasDeriv_const 1)
  apply DiffOps.hasDeriv_congr _ _ h1'
  · intro x
    have hsc := S_plus_C_ne_zero r x
    rw [← div_self hsc, div_sub_div_same]
    apply div_congr_num
    unfold two
    calc (1 + 1) * S r - (S r + C x) = (S r + S r) + (-S r + -C x) := by
          rw [right_distrib, OrderedField.one_mul, sub_eq_add_neg, neg_add]
      _ = S r + (S r + -S r) + -C x := by ac_rfl
      _ = S r + 0 + -C x := by rw [add_right_neg]
      _ = S r - C x := by rw [add_zero]; rfl
  · intro x
    rw [sub_eq_add_neg, neg_zero, add_zero, zero_mul, sub_eq_add_neg, OrderedField.zero_add]
    apply div_congr_num
    congr 1
    unfold four
    ac_rfl

/-- Exact derivative `HasDeriv (W_R r) (W_R_deriv r)`. -/
theorem W_R_hasDeriv (r : R) : DiffOps.HasDeriv (W_R r) (W_R_deriv r) := by
  have hd := DiffOps.hasDeriv_mul (th_hasDeriv (R := R)) (ratio_hasDeriv r)
  apply DiffOps.hasDeriv_congr (fun _ => rfl) _ hd
  intro x
  unfold W_R_deriv
  have hc : ch x ≠ 0 := ch_ne_zero x
  rw [sub_eq_add_neg, sub_eq_add_neg]
  congr 1
  unfold th
  rw [mul_div_assoc', neg_div, mul_neg]
  apply div_congr_num
  congr 1
  calc (sh x / ch x) * (four * S r * ch x * sh x)
      = ((sh x * (four * S r * ch x * sh x)) / ch x) := by rw [div_mul_assoc']
    _ = (((four * S r * (sh x * sh x)) * ch x) / ch x) := by apply div_congr_num; ac_rfl
    _ = four * S r * (sh x * sh x) := by rw [mul_div_cancel hc]

/-- Operator factorization `L_{0,R} f = A_R^* (A_R f) = -f'' + U_R f` for all `C^2` functions `f`. -/
theorem darboux_factorization_L0 (r : R) (f f' f'' : R → R)
    (hf : DiffOps.HasDeriv f f')
    (hf' : DiffOps.HasDeriv f' f'')
    (hAf : DiffOps.HasDeriv (opA (W_R r) f f') (fun x => f'' x - (W_R_deriv r x * f x + W_R r x * f' x))) :
    ∀ x : R,
      opAStar (W_R r) (opA (W_R r) f f') (fun t => f'' t - (W_R_deriv r t * f t + W_R r t * f' t)) x
      = -f'' x + U_R r x * f x := by
  intro x
  rw [darboux_AStar_A (W_R r) (W_R_deriv r) f f' f'' (W_R_hasDeriv r) hf hf' hAf x]
  rw [W_R_sq_add_deriv r x]

/-- Operator factorization `L_{1,R} g = A_R (A_R^* g) = -g'' + (1 + Q_{1,R}) g` for all `C^2` functions `g`. -/
theorem darboux_factorization_L1 (r : R) (g g' g'' : R → R)
    (hg : DiffOps.HasDeriv g g')
    (hg' : DiffOps.HasDeriv g' g'') :
    ∀ x : R,
      opA (W_R r) (opAStar (W_R r) g g') (fun t => -g'' t - (W_R_deriv r t * g t + W_R r t * g' t)) x
      = -g'' x + (1 + Q_1 r x) * g x := by
  intro x
  rw [darboux_A_AStar (W_R r) (W_R_deriv r) g g' g'' (W_R_hasDeriv r) hg hg' x]
  rw [W_R_sq_sub_deriv r x]
  rfl

omit [DiffOps R] in
/-- Translation zero mode `phi_R'(x) > 0` lies in `ker(A_R)`:
    `(phi_R')' - W_R * phi_R' = 0` everywhere. -/
theorem zero_mode_in_ker_A (r : R) :
    ∀ x : R, opA (W_R r) (phi_deriv r) (phi_second_deriv r) x = 0 := by
  intro x
  unfold opA W_R phi_deriv phi_second_deriv th
  have hc : ch x ≠ 0 := ch_ne_zero x
  have hsc : S r + C x ≠ 0 := S_plus_C_ne_zero r x
  have hprod : ((S r - C x) / (S r + C x)) * ((four * ch r * ch x) / (S r + C x))
      = (four * ch r * (S r - C x) * ch x) / ((S r + C x) * (S r + C x)) := by
    rw [div_mul_div hsc hsc]
    apply div_congr_num; ac_rfl
  have hterm2 : (sh x / ch x) * (((S r - C x) / (S r + C x)) * ((four * ch r * ch x) / (S r + C x)))
      = (four * ch r * sh x * (S r - C x)) / ((S r + C x) * (S r + C x)) := by
    rw [hprod, div_mul_div hc (S_plus_C_sq_ne_zero r x)]
    have e1 : sh x * (four * ch r * (S r - C x) * ch x) = (four * ch r * sh x * (S r - C x)) * ch x := by ac_rfl
    have e2 : ch x * ((S r + C x) * (S r + C x)) = ((S r + C x) * (S r + C x)) * ch x := by ac_rfl
    rw [e1, e2, ← div_expand_right (S_plus_C_sq_ne_zero r x) hc]
  rw [OrderedField.mul_assoc (sh x / ch x), hterm2, sub_self]

end DifferentialForm

end PotentialAlgebra

end DsgHalfHarmonic
