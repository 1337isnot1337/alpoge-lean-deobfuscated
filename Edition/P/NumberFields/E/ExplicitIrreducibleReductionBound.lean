/- Reading edition
Combines factorization witnesses and absolute irreducibility rigidity with numerical
estimates to establish the irreducible reduction bound using the degree twenty-four
summand.
-/

import P.NumberFields.E.ExplicitPolynomialBoundParameters
import P.NumberFields.B.BoundedRankPreservationCertificate
import P.Arithmetic.F.FactorReductionComplexityBound
import P.Arithmetic.B.BivariatePolynomialMatrixRankCriteria
import P.Arithmetic.P.PolynomialMatrixEntryHouseBounds
import P.Arithmetic.C.ConstantsOfTheCurveDerivation
import P.Arithmetic.W.WeightedDegreeOfMonicFactors

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem log_house_mul_le11 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := by
  unfold logHouse
  have hx : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc house ((x : F) * y) ≤ house (x : F) * house (y : F) := house_mul_le _ _
    _ ≤ max 1 (house (x : F)) * max 1 (house (y : F)) :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity)

private theorem factor_const_le_degree_twenty_four {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : quarticBound a N 1 ≤ degreeTwentyFourSummand a N := by
  set s := a + N + 2 with hs
  have hFrame7 : 5 ≤ s := by omega
  have h1 : N + 1 ≤ s := by omega
  have h2 : a * N + 1 ≤ s ^ 2 := by nlinarith
  have h3 : N - 1 + 1 ≤ s := by omega
  have hR : (3 * N + 1) * (3 * a * N + 1) + differentialColumnCount a N ≤ 14 * s ^ 3 := by
    unfold differentialColumnCount; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hS : (2 * N + 1) * (2 * a * N + 1) + syzygyColumnCount a N ≤ 6 * s ^ 3 := by
    unfold syzygyColumnCount; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hC : sexticBound a N ≤ 64 * s ^ 14 := by
    unfold sexticBound
    calc 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 ≤ 64 * s ^ 6 * (s ^ 2) ^ 4 := by gcongr
      _ = 64 * s ^ 14 := by ring
  have hAuxBound2 : 14 * s ^ 3 + 3 ≤ s ^ 14 := by
    have : 15 * s ^ 3 ≤ s ^ 11 * s ^ 3 := Nat.mul_le_mul_right _ (by
      calc 15 ≤ 5 ^ 11 := by norm_num
        _ ≤ s ^ 11 := Nat.pow_le_pow_left hFrame7 11)
    have : 3 ≤ s ^ 3 := by nlinarith [Nat.pow_le_pow_left hFrame7 3]
    calc 14 * s ^ 3 + 3 ≤ 15 * s ^ 3 := by omega
      _ ≤ s ^ 11 * s ^ 3 := by assumption
      _ = s ^ 14 := by ring
  have inv_seven_mem_valuation_subring : 1300 ≤ s ^ 7 := (by norm_num : 1300 ≤ 5 ^ 7).trans (Nat.pow_le_pow_left hFrame7 7)
  unfold quarticBound degreeTwentyFourSummand
  rw [← hs]
  calc 1 * ((3 * N + 1) * (3 * a * N + 1) + differentialColumnCount a N) *
          (sexticBound a N + (3 * N + 1) * (3 * a * N + 1) + differentialColumnCount a N + 3) +
        1 * ((2 * N + 1) * (2 * a * N + 1) + syzygyColumnCount a N) *
          (sexticBound a N + (2 * N + 1) * (2 * a * N + 1) + syzygyColumnCount a N + 3)
      ≤ 1 * (14 * s ^ 3) * (64 * s ^ 14 + 14 * s ^ 3 + 3) + 1 * (6 * s ^ 3) * (64 * s ^ 14 + 6 * s ^ 3 + 3) := by
        have e1 : sexticBound a N + (3 * N + 1) * (3 * a * N + 1) + differentialColumnCount a N + 3 ≤
            64 * s ^ 14 + 14 * s ^ 3 + 3 := by omega
        have e2 : sexticBound a N + (2 * N + 1) * (2 * a * N + 1) + syzygyColumnCount a N + 3 ≤
            64 * s ^ 14 + 6 * s ^ 3 + 3 := by omega
        gcongr
    _ ≤ 1 * (14 * s ^ 3) * (65 * s ^ 14) + 1 * (6 * s ^ 3) * (65 * s ^ 14) := by gcongr <;> omega
    _ = 1300 * s ^ 17 := by ring
    _ ≤ s ^ 7 * s ^ 17 := Nat.mul_le_mul_right _ inv_seven_mem_valuation_subring
    _ = s ^ 24 := by ring

private theorem le_prime_threshold {a N : ℕ} (ha : 1 ≤ a) : N ≤ hCompat8 a N := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold hCompat8
  nlinarith

theorem irreducible_reduction_bound : irreducibleReductionBound degreeTwentyFourSummand := by
  have h0 := rigidity_of_absolute_irreducibility
  have hp := bounded_witnesses_of_factorization
  intro a N F _ _ ParameterInputIndex α₁ β₁ lamInt Λ hD
  have hΛ := hD.nonneg
  have hFBound := hD.form
  have hData5 := hD.data
  have hMonoEq : ∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hD.size
  have hN1 : 1 ≤ N := by have := hData5.N2; omega
  have hC : 1 ≤ sexticBound a N := Nat.succ_le_of_lt (by unfold sexticBound; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (sexticBound a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ sexticBound a N); linarith
  obtain ⟨hFirstEntryBound, hSecondEntryBound⟩ := matrix_entry_log_house_bounds a N F ParameterInputIndex Λ hΛ hFBound hMonoEq
  obtain ⟨hUnit4, hCNonneg2, hFirstRankSize, leftRestriction⟩ := exists_rank_preservation_certificate F _ _ (differentialMatrix a N (dehomogenizeCoefficients ParameterInputIndex)) _ hl hFirstEntryBound
  obtain ⟨SymmetricOrbitExtensions, hSecondWithin, hSecondRankSize, rightRestriction⟩ := exists_rank_preservation_certificate F _ _ (syzygyMatrix a N (dehomogenizeCoefficients ParameterInputIndex)) _ hl hSecondEntryBound
  have hMappedFBound : WeightedMonicForm a N (chartTransform ParameterInputIndex) := hFBound.coord_dual_map (algebraMap (𝓞 F) F)
  have hDehomogMap : (dehomogenizeCoefficients ParameterInputIndex).map (mapRingHom (algebraMap (𝓞 F) F)) = dehomogenizePermuted (chartTransform ParameterInputIndex) := (dehomogRingPoly_map _ ParameterInputIndex).symm
  obtain ⟨hLeading, hNormBound, hbF, -⟩ := growth_bound_props hMappedFBound
  have hMappedWeightedForm := form_bound_map_field (algebraMap F (AlgebraicClosure F)) hMappedFBound
  have hClosureProperty := irreducible_dehomogenize_permuted hMappedWeightedForm hData5.geometricallyIrreducible
  have hDehomogClosureMap : dehomogenizePermuted ((chartTransform ParameterInputIndex).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (dehomogenizePermuted (chartTransform ParameterInputIndex)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := dehomogRingPoly_map _ _
  rw [hDehomogClosureMap] at hClosureProperty
  obtain ⟨hMonicAux, hIrredSpec⟩ := h0 constant_mod_of_curve_derivation F N (dehomogenizePermuted (chartTransform ParameterInputIndex)) hLeading hNormBound hN1 hClosureProperty
  obtain ⟨hFieldData, -, hFieldSpec2, -⟩ := polynomial_matrix_rank_criteria a N (𝓞 F) (dehomogenizeCoefficients ParameterInputIndex) F (algebraMap (𝓞 F) F) hN1 (by rw [hDehomogMap]; exact hbF)
  rw [hDehomogMap] at hFieldData hFieldSpec2
  have hFieldResult := hFieldData fun u w hu _ hR => hMonicAux u w hu.1 hR
  have hIrredResult := hFieldSpec2 fun x y _ hy hxy => hIrredSpec x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hUnit4 * SymmetricOrbitExtensions, mul_ne_zero hCNonneg2 hSecondWithin, ?_, ?_⟩
  · have hRAuxiliary := log_height_arithmetic_bound 1 ((3 * N + 1) * (3 * a * N + 1)) (differentialColumnCount a N) _ Λ hΛ hC
    have profile2 := log_height_arithmetic_bound 1 ((2 * N + 1) * (2 * a * N + 1)) (syzygyColumnCount a N) _ Λ hΛ hC
    rw [Nat.cast_one, one_mul] at hRAuxiliary profile2
    calc logHouse (hUnit4 * SymmetricOrbitExtensions) ≤ logHouse hUnit4 + logHouse SymmetricOrbitExtensions := log_house_mul_le11 _ _
      _ ≤ _ := add_le_add (hFirstRankSize.trans hRAuxiliary) (hSecondRankSize.trans profile2)
      _ = (quarticBound a N 1 : ℝ) * (1 + Λ) := by unfold quarticBound; push_cast; ring
      _ ≤ (degreeTwentyFourSummand a N : ℝ) * (1 + Λ) := by
        gcongr
        exact factor_const_le_degree_twenty_four hData5.a1 hData5.N2
  · intro p _ σ hu hkp
    have hERestrict : ∀ E : 𝓞 F, IsUnit (σ E) → (wittConstCoeff.comp σ) E ≠ 0 := fun E hE =>
      (hE.map wittConstCoeff).ne_zero
    have rR := leftRestriction (PrimeFieldClosure p) (wittConstCoeff.comp σ) (hERestrict hUnit4 (isUnit_of_mul_isUnit_left (by rwa [← map_mul])))
    have relationSymbol := rightRestriction (PrimeFieldClosure p) (wittConstCoeff.comp σ) (hERestrict SymmetricOrbitExtensions (isUnit_of_mul_isUnit_right (by rwa [← map_mul])))
    have hResidueFBound : WeightedMonicForm a N (reduceForm σ ParameterInputIndex) := by rw [reduce_mod_p_eq_map]; exact hFBound.coord_dual_map _
    have hResidueDehomogMap : (dehomogenizeCoefficients ParameterInputIndex).map (mapRingHom (wittConstCoeff.comp σ)) = dehomogenizePermuted (reduceForm σ ParameterInputIndex) := by
      rw [reduce_mod_p_eq_map]; exact (dehomogRingPoly_map _ ParameterInputIndex).symm
    obtain ⟨-, hnp, hDistSwap, hwp⟩ := growth_bound_props hResidueFBound
    obtain ⟨-, hResidueData, -, hResidueSpec⟩ := polynomial_matrix_rank_criteria a N (𝓞 F) (dehomogenizeCoefficients ParameterInputIndex) (PrimeFieldClosure p) (wittConstCoeff.comp σ) hN1 (by rw [hResidueDehomogMap]; exact hDistSwap)
    rw [hResidueDehomogMap] at hResidueData hResidueSpec
    have hpBound : N < p := lt_of_le_of_lt (le_prime_threshold hData5.a1) hkp
    by_contra hni
    rw [hResidueFBound.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hni fun h1 => by
      have := hResidueFBound.deg; rw [h1, natDegree_one] at this; omega
    have hfac : dehomogenizePermuted (reduceForm σ ParameterInputIndex) = dehomogenizePermuted f * dehomogenizePermuted g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨hDenNe, hCases⟩ := hp homogeneous_factor_bounds (PrimeFieldClosure p) p a N _ (dehomogenizePermuted f) (dehomogenizePermuted g) hfac (hf.map _) (hg.map _)
      (by unfold dehomogenizePermuted; rw [hf.natDegree_map]; omega) (by unfold dehomogenizePermuted; rw [hg.natDegree_map]; omega) hnp hpBound hwp
    rcases hCases with ⟨u, w, hu, hw', hR, hCaseConclusion⟩ | ⟨x, y, hx, hy, hxy, hCaseConclusion⟩
    · have := hResidueData hDenNe u w hu hw' hR hCaseConclusion; omega
    · have := hResidueSpec x y hx hy hxy hCaseConclusion; omega

end ArithmeticCore.NumberFields
