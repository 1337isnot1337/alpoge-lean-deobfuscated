/- Reading edition
Proves that the profile overlap between a weight array restricted to a finite set of
representatives and its slice at an excluded representative vanishes identically.
-/

module

public import P.Zeta.S.SliceRestrictionAndDigitInvariance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SliceDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : ZeroDensityData2 L)

theorem overlap_restrict_slice_eq_zero (m : ℕ) (v : WeightProfile L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ}
    (hV : V ∉ A) : totalCrossEnergy m (E.weight3 (restrictWeights2 E v A)) (E.weight3 (E.restrictToClass v V)) = 0 := by
  classical
  have hDisjointLt : ∀ {i i' : ℕ}, i < i' → ∀ μ, μ ∈ E.g.schemeTensor i → μ ∈ E.g.schemeTensor i' → False := by
    intro i i' h μ hμ hμ'
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at hμ hμ'
    have hii : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have hle : ((i : ℝ) + 1) * E.g.η ≤ (i' : ℝ) * E.g.η :=
      mul_le_mul_of_nonneg_right hii E.g.etaPos.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) E.g.betaPos.le
    linarith [hμ.2, hμ'.1]
  have hdisj : ∀ {j j' : ℕ}, j ≠ j' → ∀ μ, μ ∈ E.bandSet j → μ ∈ E.bandSet j' → False := by
    intro j j' hjNe μ hμ hμ'
    simp only [ZeroDensityData2.bandSet, Set.mem_iUnion] at hμ hμ'
    obtain ⟨t, ht, hμt⟩ := hμ
    obtain ⟨t', ht', hMuMem⟩ := hμ'
    rcases lt_trichotomy t t' with h | rfl | h
    · exact hDisjointLt h μ hμt hMuMem
    · simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht ht'
      rcases Nat.lt_or_gt_of_ne hjNe with h | h
      · have : (j + 1) * E.N₁ ≤ j' * E.N₁ := Nat.mul_le_mul_right _ h
        omega
      · have : (j' + 1) * E.N₁ ≤ j * E.N₁ := Nat.mul_le_mul_right _ h
        omega
    · exact hDisjointLt h μ hMuMem hμt
  have hWeightMulZero : ∀ τ k μ, E.weight3 (restrictWeights2 E v A) τ k μ * E.weight3 (E.restrictToClass v V) τ k μ = 0 := by
    intro τ k μ
    simp only [ZeroDensityData2.weight3, restrictWeights2, ZeroDensityData2.restrictToClass]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hjNe : j = j'
    · subst hjNe
      by_cases hA : E.frobeniusNormalize (τ, j) ∈ A
      · have hMapNeV : E.frobeniusNormalize (τ, j) ≠ V := fun h => hV (h ▸ hA)
        simp [hMapNeV]
      · simp [hA]
    · by_cases hμ : μ ∈ E.bandSet j
      · by_cases hμ' : μ ∈ E.bandSet j'
        · exact (hdisj hjNe μ hμ hμ').elim
        · simp [Set.indicator, hμ']
      · simp [Set.indicator, hμ]
  unfold totalCrossEnergy crossEnergy
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun k _ => ?_
  have hz : ∀ μ : ℝ, ((E.weight3 (restrictWeights2 E v A) τ k μ : ℝ) * (E.weight3 (E.restrictToClass v V) τ k μ : ℝ)) / μ = 0 := by
    intro μ
    rw [← NNReal.coe_mul, hWeightMulZero, NNReal.coe_zero, zero_div]
  simp only [hz, MeasureTheory.integral_zero]

end ZetaTheory.ZeroDensityData2.SliceDecomposition

end
