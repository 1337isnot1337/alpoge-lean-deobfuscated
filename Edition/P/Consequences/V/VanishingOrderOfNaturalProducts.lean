/- Reading edition
Shows that if a product of two natural numbers, the second nonzero, has zero vanishing
order at a prime, then the first factor also has zero vanishing order there.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private theorem vanishing_order_nat_cast_nonneg {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ projectiveVanishingOrder w (n : L) := by
  unfold projectiveVanishingOrder
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

theorem order_left_eq_zero_of_mul {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {x y : ℕ} (hy : y ≠ 0) (h : projectiveVanishingOrder w ((x : L) * y) = 0) : projectiveVanishingOrder w (x : L) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  · have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
    have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
    have hmul : projectiveVanishingOrder w ((x : L) * y) = projectiveVanishingOrder w (x : L) + projectiveVanishingOrder w (y : L) := by
      unfold projectiveVanishingOrder
      rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
        ((Valuation.ne_zero_iff _).2 hy'), neg_add]
    rw [hmul] at h
    have := vanishing_order_nat_cast_nonneg w x
    have := vanishing_order_nat_cast_nonneg w y
    omega

end ArithmeticResults.DegreeTheory
