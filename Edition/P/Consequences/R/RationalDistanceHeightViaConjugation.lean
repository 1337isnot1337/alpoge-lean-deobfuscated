/- Reading edition
Expresses squared complex distance as the image of a difference times its conjugate and
uses a height comparison to bound rational distances between embedded field elements.
-/

module

public import P.Consequences.R.RationalDistanceHeightReductions
public import P.Consequences.N.NumberFieldHeightAutomorphismInvariance
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open StatementData

private theorem dist_sq_eq_map_sub_mul_conj {F : Type} [Field F] [CharZero F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ)
    (hφ : ∀ x, φ (τ x) = starRingEnd ℂ (φ x)) (x y : F) :
    ((dist (φ x) (φ y) : ℝ) : ℂ) ^ 2 = φ ((x - y) * τ (x - y)) := by
  rw [map_mul, hφ, Complex.mul_conj, Complex.normSq_eq_norm_sq, map_sub, dist_eq_norm]
  push_cast
  rfl

theorem derive_rational_distance_height_bound : FieldHeightToDistanceReduction := by
  intro hwAux7 F _ _ τ φ hφ b x y hx hy ⟨t, hdist⟩
  refine ⟨t, (hwAux7 F t (2 * b + 1)).2 ?_, hdist⟩
  have hsq : (t : F) ^ 2 = (x - y) * τ (x - y) := by
    apply φ.injective
    rw [← dist_sq_eq_map_sub_mul_conj τ φ hφ, hdist, map_pow, map_ratCast]
    push_cast
    rfl
  have hPowBound8 := ArithmeticResults.ht_pow (t : F) 2
  have hmul := ArithmeticResults.ht_mul_le (x - y) (τ (x - y))
  have hsub := ArithmeticResults.ht_sub_le x y
  rw [hsq, Nat.cast_ofNat] at hPowBound8
  rw [height_automorphism_invariant F τ] at hmul
  have hlog := Real.log_two_lt_d9
  push_cast
  linarith

end ArithmeticResults.HomogeneousMap
