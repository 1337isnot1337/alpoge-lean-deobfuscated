/- Reading edition
Bounds the sum of log norms of primes with small positive order by the sum over S. The radical
estimate then gives either vanishing of a permuted octic or a height bound for the tuple.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace pivot_of_dichotomy

theorem map_plane_octic_form {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : Fin 4 → R) :
    f (planeOcticForm u) = planeOcticForm (f ∘ u) := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, Function.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem small_order_sum_le_prime_log_norm_sum {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (a : Fin 4 → F) (hF : ValuationAdmissibility S a) : smallOrderCount a ≤ primeLogNormSum (· ∈ S) := by
  refine ArithmeticCore.DiophantineExamples.Field.exceptional_quadruple_finiteness.count_mono_of_finite2 _ _ hS ?_
  rintro v ⟨i, j, hj, hlt, hgt⟩
  by_contra hWitness
  rcases hF v hWitness j hj i with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · exact absurd h (not_le.2 hgt)

end pivot_of_dichotomy

theorem pivot_of_dichotomy : FullTupleBoundFromRadicalBound := by
  intro hT hO F _ _ S hS a hP hF
  rcases hT F a hP with h | h
  · left
    obtain ⟨j, hj⟩ := hO _ _ h
    refine ⟨j, ?_⟩
    have e : planeOcticForm ((fun i => algebraMap F (AlgebraicClosure F) (a i)) ∘ swapOneSucc j) =
        algebraMap F (AlgebraicClosure F) (planeOcticForm (a ∘ swapOneSucc j)) := by
      rw [pivot_of_dichotomy.map_plane_octic_form]; rfl
    rw [e] at hj
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).1 hj
  · right
    have hw := pivot_of_dichotomy.small_order_sum_le_prime_log_norm_sum S hS a hF
    have h0 : (0 : ℝ) ≤ (ack 13 28 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hw h0]

end ArithmeticCore.PlaneOctic2
