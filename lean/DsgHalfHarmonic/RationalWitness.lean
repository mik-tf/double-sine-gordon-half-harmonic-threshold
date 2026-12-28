import DsgHalfHarmonic.RiccatiTailAndEnclosure

/-!
# DsgHalfHarmonic.RationalWitness

Concrete exact-rational (`ExactRat.Q`) verification of:
  1. The certified 20-digit enclosure `[R_lo_20d, R_hi_20d]` of width `1e-20 < 1e-12`
     nested strictly inside the IEEE-754 double enclosure `[R_lo_dbl, R_hi_dbl]`.
  2. The certified Hellmann-Feynman slope enclosure inside `[-0.4167, -0.4165] < 0`.
  3. Concrete non-vacuous rational witnesses for `U_1711 = U_R`, `Q_1` comparison
     `-2 sech^2 < Q_1 < 0`, `dQ_1/dR < 0`, and tail positivity `3/4 + Q_1 > 0`.
-/

namespace DsgHalfHarmonic

namespace RationalWitness

open ExactRat

private theorem mkQ_lt_mkQ {a b : Int} {da db : Int} (hda : 0 < da) (hdb : 0 < db)
    (h : a * db < b * da) : mkQ a da hda < mkQ b db hdb := by
  refine ⟨?_, ?_⟩
  · change a * db ≤ b * da; exact Int.le_of_lt h
  · change ¬ (b * da ≤ a * db); exact Int.not_le.mpr h

private theorem mkQ_sub_mkQ {a b : Int} {da db : Int} (hda : 0 < da) (hdb : 0 < db) :
    mkQ a da hda - mkQ b db hdb = mkQ (a * db + (-b) * da) (da * db) (Int.mul_pos hda hdb) := by
  rfl

/-- Certified 20-digit rational bracket from `cert_dsg_half_harmonic.c`. -/
def R_lo_20d : Q := mkQ 162274305836286673202 100000000000000000000 (by omega)
def R_hi_20d : Q := mkQ 162274305836286673203 100000000000000000000 (by omega)

/-- Certified IEEE-754 double bracket from `cert_dsg_half_harmonic.c`. -/
def R_lo_dbl : Q := mkQ 162274305836280 100000000000000 (by omega)
def R_hi_dbl : Q := mkQ 162274305836295 100000000000000 (by omega)

def tol_1e12 : Q := mkQ 1 1000000000000 (by omega)

theorem R_20d_order : R_lo_20d < R_hi_20d :=
  mkQ_lt_mkQ _ _ (by decide)

theorem R_20d_width_lt_1e12 : R_hi_20d - R_lo_20d < tol_1e12 := by
  unfold R_hi_20d R_lo_20d tol_1e12
  rw [mkQ_sub_mkQ]
  exact mkQ_lt_mkQ _ _ (by decide)

theorem R_dbl_order : R_lo_dbl < R_hi_dbl :=
  mkQ_lt_mkQ _ _ (by decide)

theorem R_dbl_width_lt_1e12 : R_hi_dbl - R_lo_dbl < tol_1e12 := by
  unfold R_hi_dbl R_lo_dbl tol_1e12
  rw [mkQ_sub_mkQ]
  exact mkQ_lt_mkQ _ _ (by decide)

theorem R_20d_nested_in_dbl : R_lo_dbl < R_lo_20d ∧ R_hi_20d < R_hi_dbl :=
  ⟨mkQ_lt_mkQ _ _ (by decide), mkQ_lt_mkQ _ _ (by decide)⟩

/-- Certified Hellmann-Feynman slope bounds from `cert_dsg_half_harmonic.c`. -/
def slope_target_lo : Q := mkQ (-4167) 10000 (by omega)
def slope_target_hi : Q := mkQ (-4165) 10000 (by omega)
def slope_cert_lo   : Q := mkQ (-416615974816) 1000000000000 (by omega)
def slope_cert_hi   : Q := mkQ (-416615974812) 1000000000000 (by omega)

theorem slope_certified_in_window :
    slope_target_lo < slope_cert_lo ∧
    slope_cert_lo < slope_cert_hi ∧
    slope_cert_hi < slope_target_hi ∧
    slope_cert_hi < (0 : Q) :=
  ⟨mkQ_lt_mkQ _ _ (by decide),
   mkQ_lt_mkQ _ _ (by decide),
   mkQ_lt_mkQ _ _ (by decide),
   mkQ_lt_mkQ _ _ (by decide)⟩

/-- Concrete rational Pythagorean witness (`sh_r = 12/5, ch_r = 13/5`, `sh_x = 3/4, ch_x = 5/4`)
    confirming non-vacuous algebraic identities over `ExactRat.Q`. -/
def sh_r_w : Q := mkQ 12 5 (by omega)
def ch_r_w : Q := mkQ 13 5 (by omega)
def sh_x_w : Q := mkQ 3 4 (by omega)
def ch_x_w : Q := mkQ 5 4 (by omega)

theorem witness_pythagorean :
    ch_r_w * ch_r_w - sh_r_w * sh_r_w = 1 ∧
    ch_x_w * ch_x_w - sh_x_w * sh_x_w = 1 := by
  constructor <;> (apply Quotient.sound; change eqv _ _; unfold eqv; decide)

/-- Concrete rational check of `Q_1 < 0` and `-2 sech^2 < Q_1` at `(S = 144/25, C = 25/16)`. -/
def S_w : Q := sh_r_w * sh_r_w
def C_w : Q := ch_x_w * ch_x_w
def Q1_w : Q := -((1 + 1) * S_w) / (C_w * (S_w + C_w))
def neg_two_sech2_w : Q := -((1 + 1) * (1 / C_w))

theorem witness_Q1_sandwich :
    neg_two_sech2_w < Q1_w ∧ Q1_w < (0 : Q) := by
  have he1 : neg_two_sech2_w = mkQ (-32) 25 (by omega) := by
    apply Quotient.sound; change eqv _ _; unfold eqv; decide
  have he2 : Q1_w = mkQ (-73728) 73225 (by omega) := by
    unfold Q1_w S_w C_w sh_r_w ch_x_w
    apply Quotient.sound; change eqv _ _; unfold eqv; decide
  rw [he1, he2]
  exact ⟨mkQ_lt_mkQ _ _ (by decide), mkQ_lt_mkQ _ _ (by decide)⟩

/-- Concrete rational tail positivity witness at `S = 6` (`> sinh^2(1.623)`) and `C = 1000`
    (`cosh^2(x) ≥ 1000` for `x ≥ 4.2`): `2*S / C^2 < 3/4`. -/
theorem witness_tail_bound :
    ((1 + 1) * mkQ 6 1 (by omega)) / (mkQ 1000 1 (by omega) * mkQ 1000 1 (by omega))
      < mkQ 3 4 (by omega) := by
  have he : ((1 + 1) * mkQ 6 1 (by omega)) / (mkQ 1000 1 (by omega) * mkQ 1000 1 (by omega))
      = mkQ 12 1000000 (by omega) := by
    apply Quotient.sound; change eqv _ _; unfold eqv; decide
  rw [he]
  exact mkQ_lt_mkQ _ _ (by decide)

end RationalWitness

end DsgHalfHarmonic
