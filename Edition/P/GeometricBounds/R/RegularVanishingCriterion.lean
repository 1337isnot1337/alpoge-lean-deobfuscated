/- Reading edition
Proves a regular Laurent function on a normalized branch vanishes whenever all its
coefficients of nonpositive index vanish, assuming the branch and divisibility hypotheses.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.R.RelationVectorConstruction
import P.GeometricBounds.H.HomogeneousDivisionByMonicForm
import P.GeometricBounds.R.RegularFunctionHomogeneousCriterion
import P.GeometricBounds.L.LaurentAdjoinApproximation
import P.GeometricBounds.H.HomogeneousLowDegreeVanishing

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RegularVanishingCriterion

open ArithmeticCore.MilnorWood2.PlaneCurveHeights ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RelationVectorConstruction

variable {D : Type} [CommRing D] [IsDomain D]

theorem regular_eq_zero_of_nonpos_coeff_zero (hB : LaurentBranchProperties) (hK : DivisibilityOfBranchVanishing) {δ : ℕ} {G : CoordDual D} {X : Fin 3 → D⸨X⸩}
    (hP : IsNormalizedPlaneBranch δ G X) {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) :
    ∀ y ∈ regularSubalgebra3 X, (∀ n ≤ 0, y.coeff n = 0) → y = 0 := by
  intro y hy hy0
  obtain ⟨hG, hS, h1, hDegPos, hX1, ρ, hρ⟩ := hP
  have hc := hρ.2.1
  have c0 : (X 0).coeff 0 = 0 := by simpa using (hc 0).1
  have c1 : (X 1).coeff 0 = 1 := by simpa using (hc 1).1
  have c2 : (X 2).coeff 0 = 0 := by simpa using (hc 2).1
  have hreg : HasLocalRepresentation X y := (((hB δ D G hG).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, e1⟩, ⟨N', H', hHPrime, e2⟩⟩ :=
    (Descent10.RegularFunctionBasisExists.RegularDifferentialCriterion2.isRegularDifferentialCoeff_iff c0 c1 c2 y).mp hreg
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases hn.lt_or_eq with h | h
    · exact (hc 2).2 n h
    · rw [h]; exact c2
  obtain ⟨hNLt, hu, hw, ht⟩ := hE (N + N')
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hNLt
  have hyR : y ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := by
    refine Descent10.RegularFunctionBasisExists.LaurentAdjoinApproximation.exists_truncated_range_approx hDegPos hX1 hz (N := N) (M := N + N' + 1) (by omega)
      ⟨E (N + N'), rfl⟩ hu hw ht (fun n hn => hy0 n hn.le) ⟨H, e1.symm⟩ ?_
    refine ⟨H' * MvPolynomial.X 2 ^ (N + 1), ?_⟩
    show aeval X (H' * MvPolynomial.X 2 ^ (N + 1)) = _
    rw [map_mul, map_pow, aeval_X, ← e2, mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨K, hK2⟩ := hyR
  have hAevalK : aeval X K = y := hK2
  have hPowerId := homogenize_isHomogeneous3 (F := K) (D := K.totalDegree) le_rfl
  obtain ⟨Q, K0, hK0, hKZeroSpec2, hKHeight⟩ := Descent10.RegularFunctionBasisExists.HomogeneousDivisionByMonic.exists_linear_form_decomposition hδ hG h1 hPowerId
  obtain ⟨Q', H0, hH0Hom, hH0Deg, hHeightEq⟩ := Descent10.RegularFunctionBasisExists.HomogeneousDivisionByMonic.exists_linear_form_decomposition hδ hG h1 hH
  have hGX : aeval X G = 0 := hρ.1
  have vK : aeval X K0 = y := by
    have := congrArg (aeval X) hKHeight
    rw [aeval_homogenize hX1, map_add, map_mul, hGX, zero_mul, zero_add] at this
    rw [← this, hAevalK]
  have hAevalH0 : aeval X H0 = aeval X H := by
    have := congrArg (aeval X) hHeightEq
    rw [map_add, map_mul, hGX, zero_mul, zero_add] at this
    exact this.symm
  set degK := K.totalDegree
  set F : CoordDual D := MvPolynomial.X 0 ^ N * K0 - MvPolynomial.X 1 ^ degK * H0 with hFDef
  have hFHom : F.IsHomogeneous (N + degK) := by
    refine ((isHomogeneous_X_pow 0 N).mul hK0).sub ?_
    rw [add_comm]
    exact (isHomogeneous_X_pow 1 degK).mul hH0Hom
  have hDegLt : degreeOf 2 F < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le 2 _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact hKZeroSpec2
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact hH0Deg
  have hF0 : aeval X F = 0 := by
    rw [hFDef, map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, vK, hAevalH0, ← e1, hX1, one_pow,
      one_mul, mul_comm, sub_self]
  have hResult := Descent10.RegularFunctionBasisExists.HomogeneousLowDegreeVanishing.eq_zero_of_aeval_eq_zero_of_degreeOf_lt hK ⟨hG, hS, h1, hDegPos, hX1, ρ, hρ⟩ hFHom hDegLt hF0
  have hEq : MvPolynomial.X 0 ^ N * K0 = MvPolynomial.X 1 ^ degK * H0 := sub_eq_zero.mp hResult
  have hsupp : ∀ m ∈ K0.support, m = Finsupp.single 1 degK := by
    intro m hm
    have hCoeffNe : (MvPolynomial.X 0 ^ N * K0).coeff (Finsupp.single 0 N + m) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hm
    rw [hEq, X_pow_eq_monomial, coeff_monomial_mul'] at hCoeffNe
    split_ifs at hCoeffNe with hle
    · have hdm : m 0 + m 1 + m 2 = degK := by
        have := hK0 (mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      have hLe := Finsupp.le_def.mp hle 1
      simp at hLe
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hCoeffNe
  have hKZeroMonomial : K0 = monomial (Finsupp.single 1 degK) (K0.coeff (Finsupp.single 1 degK)) := by
    ext m
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra hCoeffNe
      exact h (hsupp m (mem_support_iff.mpr hCoeffNe)).symm
  have hyc : y = algebraMap D D⸨X⸩ (K0.coeff (Finsupp.single 1 degK)) := by
    rw [← vK]
    conv_lhs => rw [hKZeroMonomial]
    rw [aeval_monomial, Finsupp.prod_single_index (by simp), hX1, one_pow, mul_one]
  have hc0 : K0.coeff (Finsupp.single 1 degK) = 0 := by
    have := hy0 0 le_rfl
    rw [hyc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
    simpa using this
  rw [hyc, hc0, map_zero]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RegularVanishingCriterion
