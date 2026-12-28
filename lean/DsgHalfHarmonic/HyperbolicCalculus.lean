import DsgHalfHarmonic.OrderedField

/-!
# DsgHalfHarmonic.HyperbolicCalculus

Ordered-field hyperbolic calculus (`sinh`, `cosh`, `sech^2`, `tanh`) and
relational derivative calculus `HasDeriv` with exact sum, product, quotient,
and hyperbolic differentiation rules, plus first-order Darboux factorization
operators `A_W f = f' - W * f` and `A_W^* f = -f' - W * f`.
-/

namespace DsgHalfHarmonic

class HyperbolicField (R : Type) extends OrderedField R where
  sh : R → R
  ch : R → R
  ch_sq_sub_sh_sq : ∀ x : R, ch x * ch x - sh x * sh x = 1
  ch_ge_one : ∀ x : R, 1 ≤ ch x
  sh_zero : sh 0 = 0
  ch_zero : ch 0 = 1
  sh_pos : ∀ x : R, 0 < x → 0 < sh x
  sh_strictMono : ∀ a b : R, a < b → sh a < sh b

class DiffOps (R : Type) [HyperbolicField R] where
  HasDeriv : (R → R) → (R → R) → Prop
  hasDeriv_const : ∀ c : R, HasDeriv (fun _ => c) (fun _ => 0)
  hasDeriv_add : ∀ {f f' g g' : R → R},
    HasDeriv f f' → HasDeriv g g' → HasDeriv (fun x => f x + g x) (fun x => f' x + g' x)
  hasDeriv_sub : ∀ {f f' g g' : R → R},
    HasDeriv f f' → HasDeriv g g' → HasDeriv (fun x => f x - g x) (fun x => f' x - g' x)
  hasDeriv_neg : ∀ {f f' : R → R},
    HasDeriv f f' → HasDeriv (fun x => -f x) (fun x => -f' x)
  hasDeriv_mul : ∀ {f f' g g' : R → R},
    HasDeriv f f' → HasDeriv g g' →
    HasDeriv (fun x => f x * g x) (fun x => f' x * g x + f x * g' x)
  hasDeriv_div : ∀ {f f' g g' : R → R},
    HasDeriv f f' → HasDeriv g g' → (∀ x : R, g x ≠ 0) →
    HasDeriv (fun x => f x / g x) (fun x => (f' x * g x - f x * g' x) / (g x * g x))
  hasDeriv_sh : HasDeriv HyperbolicField.sh HyperbolicField.ch
  hasDeriv_ch : HasDeriv HyperbolicField.ch HyperbolicField.sh
  hasDeriv_congr : ∀ {f₁ f₁' f₂ f₂' : R → R},
    (∀ x, f₁ x = f₂ x) → (∀ x, f₁' x = f₂' x) → HasDeriv f₁ f₁' → HasDeriv f₂ f₂'
  strictAnti_of_neg_deriv : ∀ {f f' : R → R},
    HasDeriv f f' → (∀ x : R, 0 < x → f' x < 0) →
    ∀ {a b : R}, 0 < a → a < b → f b < f a

section HyperbolicLemmas

variable {R : Type} [HyperbolicField R]

abbrev sh (x : R) : R := HyperbolicField.sh x
abbrev ch (x : R) : R := HyperbolicField.ch x

theorem ch_pos (x : R) : (0 : R) < ch x :=
  lt_of_lt_of_le zero_lt_one (HyperbolicField.ch_ge_one x)

theorem ch_ne_zero (x : R) : ch x ≠ 0 := ne_of_gt (ch_pos x)

theorem ch_sq_pos (x : R) : (0 : R) < ch x * ch x :=
  mul_pos (ch_pos x) (ch_pos x)

theorem ch_sq_ge_one (x : R) : (1 : R) ≤ ch x * ch x := by
  have h1 : (1 : R) ≤ ch x := HyperbolicField.ch_ge_one x
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt zero_lt_one)
  rw [mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt (ch_pos x))
  rw [mul_one] at h3
  exact OrderedField.le_trans h1 h3

theorem ch_sq_eq_one_add_sh_sq (x : R) : ch x * ch x = 1 + sh x * sh x := by
  have h := HyperbolicField.ch_sq_sub_sh_sq x
  have h1 : (ch x * ch x - sh x * sh x) + sh x * sh x = 1 + sh x * sh x :=
    congrArg (· + sh x * sh x) h
  rwa [sub_add_cancel] at h1

theorem sh_sq_nonneg (x : R) : (0 : R) ≤ sh x * sh x := sq_nonneg (sh x)

theorem sh_sq_pos {r : R} (hr : 0 < r) : (0 : R) < sh r * sh r :=
  mul_pos (HyperbolicField.sh_pos r hr) (HyperbolicField.sh_pos r hr)

def th (x : R) : R := sh x / ch x
def sech2 (x : R) : R := 1 / (ch x * ch x)

theorem sech2_pos (x : R) : (0 : R) < sech2 x :=
  div_pos zero_lt_one (ch_sq_pos x)

theorem inv_mul_inv {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    OrderedField.inv a * OrderedField.inv b = OrderedField.inv (a * b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : (a * b) * (OrderedField.inv a * OrderedField.inv b) = 1 := by
    calc (a * b) * (OrderedField.inv a * OrderedField.inv b)
        = (a * OrderedField.inv a) * (b * OrderedField.inv b) := by
            rw [OrderedField.mul_assoc, mul_left_comm b (OrderedField.inv a), ← OrderedField.mul_assoc]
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

theorem div_mul_div {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc (a * OrderedField.inv b) * (c * OrderedField.inv d)
      = (a * c) * (OrderedField.inv b * OrderedField.inv d) := by
          rw [OrderedField.mul_assoc, mul_left_comm (OrderedField.inv b) c, ← OrderedField.mul_assoc]
    _ = (a * c) * OrderedField.inv (b * d) := by rw [inv_mul_inv hb hd]

theorem div_add_div_same (a b c : R) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem div_sub_div_same (a b c : R) : a / c - b / c = (a - b) / c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← neg_mul, ← right_distrib]

theorem one_sub_th_sq (x : R) : 1 - th x * th x = sech2 x := by
  unfold th sech2
  have hc : ch x ≠ 0 := ch_ne_zero x
  have hcc : ch x * ch x ≠ 0 := mul_ne_zero hc hc
  have hsub := HyperbolicField.ch_sq_sub_sh_sq x
  rw [div_mul_div hc hc]
  calc 1 - (sh x * sh x) / (ch x * ch x)
      = (ch x * ch x) / (ch x * ch x) - (sh x * sh x) / (ch x * ch x) := by rw [div_self hcc]
    _ = (ch x * ch x - sh x * sh x) / (ch x * ch x) := div_sub_div_same _ _ _
    _ = 1 / (ch x * ch x) := by rw [hsub]

end HyperbolicLemmas

section DarbouxOperators

variable {R : Type} [HyperbolicField R] [DiffOps R]

/-- First-order annihilation operator `A_W f = f' - W * f`. -/
def opA (W f f' : R → R) (x : R) : R := f' x - W x * f x

/-- Formal adjoint `A_W^* g = -g' - W * g`. -/
def opAStar (W g g' : R → R) (x : R) : R := -g' x - W x * g x

/-- Algebraic Darboux factorization identity for `A^* A`:
    `A_W^* (A_W f) = -f'' + (W^2 + W') * f` for any `C^2` function `f`. -/
theorem darboux_AStar_A (W W' f f' f'' : R → R)
    (hW : DiffOps.HasDeriv W W')
    (hf : DiffOps.HasDeriv f f')
    (hf' : DiffOps.HasDeriv f' f'')
    (hAf : DiffOps.HasDeriv (opA W f f') (fun x => f'' x - (W' x * f x + W x * f' x))) :
    ∀ x : R,
      opAStar W (opA W f f') (fun t => f'' t - (W' t * f t + W t * f' t)) x
      = -f'' x + (W x * W x + W' x) * f x := by
  intro x
  have _ := hW; have _ := hf; have _ := hf'; have _ := hAf
  unfold opAStar opA
  dsimp only
  simp only [sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_add, neg_neg, mul_neg]
  calc -f'' x + (W' x * f x + W x * f' x) + (-(W x * f' x) + W x * (W x * f x))
      = -f'' x + (W' x * f x + (W x * f' x + -(W x * f' x)) + (W x * W x) * f x) := by
          rw [OrderedField.add_assoc (-f'' x), OrderedField.add_assoc (W' x * f x),
              ← OrderedField.add_assoc (W x * f' x), ← OrderedField.add_assoc (W' x * f x),
              OrderedField.mul_assoc]
    _ = -f'' x + (W' x * f x + 0 + (W x * W x) * f x) := by rw [add_right_neg]
    _ = -f'' x + (W x * W x * f x + W' x * f x) := by
          rw [add_zero, OrderedField.add_comm (W' x * f x)]

/-- Algebraic Darboux factorization identity for `A A^*`:
    `A_W (A_W^* g) = -g'' + (W^2 - W') * g` for any `C^2` function `g`. -/
theorem darboux_A_AStar (W W' g g' g'' : R → R)
    (hW : DiffOps.HasDeriv W W')
    (hg : DiffOps.HasDeriv g g')
    (hg' : DiffOps.HasDeriv g' g'') :
    ∀ x : R,
      opA W (opAStar W g g') (fun t => -g'' t - (W' t * g t + W t * g' t)) x
      = -g'' x + (W x * W x - W' x) * g x := by
  intro x
  have _ := hW; have _ := hg; have _ := hg'
  unfold opA opAStar
  dsimp only
  simp only [sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_add, neg_neg, mul_neg]
  calc -g'' x + (-(W' x * g x) + -(W x * g' x)) + (W x * g' x + W x * (W x * g x))
      = -g'' x + (-(W' x * g x) + (-(W x * g' x) + W x * g' x) + (W x * W x) * g x) := by
          rw [OrderedField.add_assoc (-g'' x), OrderedField.add_assoc (-(W' x * g x)),
              ← OrderedField.add_assoc (-(W x * g' x)), ← OrderedField.add_assoc (-(W' x * g x)),
              OrderedField.mul_assoc]
    _ = -g'' x + (-(W' x * g x) + 0 + (W x * W x) * g x) := by rw [OrderedField.add_left_neg]
    _ = -g'' x + ((W x * W x) * g x + (-W' x) * g x) := by
          rw [add_zero, OrderedField.add_comm (-(W' x * g x)), ← neg_mul]

/-- Explicit derivative rule for `opA W f f'` when `W`, `f`, `f'` are differentiable. -/
theorem hasDeriv_opA {W W' f f' f'' : R → R}
    (hW : DiffOps.HasDeriv W W') (hf : DiffOps.HasDeriv f f') (hf' : DiffOps.HasDeriv f' f'') :
    DiffOps.HasDeriv (opA W f f') (fun x => f'' x - (W' x * f x + W x * f' x)) :=
  DiffOps.hasDeriv_sub hf' (DiffOps.hasDeriv_mul hW hf)

end DarbouxOperators

end DsgHalfHarmonic
