/- Reading edition
Shows that coprime polynomials of maximum degree n ≥ 1 admit Bézout coefficients of degree
at most n − 1.
-/

module
public import P.Consequences.C.ConjugateInterpolationAndDistanceGeometry

@[expose] public section

namespace ArithmeticResults.AuxiliaryLemmas

open Polynomial

theorem exists_bezout_natDegree_le_pred : DegreeBoundedBezout := by
  intro K _ A B n hAB hn hmax
  have hA : A.natDegree ≤ n := hmax ▸ le_max_left _ _
  have hBDeg : B.natDegree ≤ n := hmax ▸ le_max_right _ _
  obtain ⟨u₀, v₀, h⟩ := id hAB
  rcases Nat.eq_zero_or_pos B.natDegree with hB | hB
  · obtain ⟨b, rfl⟩ : ∃ b, B = C b := ⟨_, eq_C_of_natDegree_eq_zero hB⟩
    have hb : b ≠ 0 := by
      rintro rfl
      rw [C_0, isCoprime_zero_right] at hAB
      have hunit := natDegree_eq_zero_of_isUnit hAB
      simp only [natDegree_C, hunit, max_self] at hmax
      omega
    refine ⟨0, C b⁻¹, ?_, by simp, by simp⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hb, C_1]
  · have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt hB
    have hu : (u₀ % B).natDegree < B.natDegree := natDegree_mod_lt u₀ hB.ne'
    have hsum : u₀ % B * A + (v₀ + u₀ / B * A) * B = 1 := by
      linear_combination h + A * EuclideanDomain.div_add_mod u₀ B
    refine ⟨u₀ % B, v₀ + u₀ / B * A, hsum, by omega, ?_⟩
    rcases eq_or_ne (v₀ + u₀ / B * A) 0 with hWitness | hWitness
    · simp [hWitness]
    have hDegSum : (v₀ + u₀ / B * A).natDegree + B.natDegree ≤ (u₀ % B * A).natDegree := by
      rw [← natDegree_mul hWitness hB0, eq_sub_of_add_eq' hsum]
      refine (natDegree_sub_le _ _).trans (max_le (by simp) le_rfl)
    have := natDegree_mul_le (p := u₀ % B) (q := A)
    omega

end ArithmeticResults.AuxiliaryLemmas
