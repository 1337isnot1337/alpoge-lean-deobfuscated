/- Reading edition
Bounds the norm of a finite box sum by the sum of norms and obtains a reciprocal scale
Gram bound for vanishing profiles.
-/

module
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2.ZeroProfileEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_foldr_box_add_le (w : Setup2 L) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    norm2 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => norm2 (u i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (AuxiliaryTheory.PrimeCoordinates.EventMeasure.norm_box_le_add _ _).trans (add_le_add le_rfl ih)

theorem norm_finset_box_sum_le (w : Setup2 L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  unfold coneSum
  refine (norm_foldr_box_add_le w u s.toList).trans (le_of_eq ?_)
  exact Finset.sum_map_toList s fun i => norm2 (u i)

theorem gram_partition_le_of_zero_profiles (w : Setup2 L) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeightsFamily sc q a) (ha : ∀ τ', a τ' = 0) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Γ : Type} [Fintype Γ]
    (Z : SampleDomain → Γ) (hDataZ : Loc Z) (hcard : Real.log (Fintype.card Γ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ 8)⁻¹)
    (hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T) :
    pairing2 (w.sumVanishingWeights J X) (partitionValue w.W Z) ≤ 1 / sc.T := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
  have hYNormUpper : ∀ τ', norm2 ((J τ').Y X) ≤ √(100 * sc.e * sc.T) := by
    intro τ'
    have hg := Setup2.VanishingWeights.normSq_sub_crossEnergy_le w (J τ') hX
    have hSelfTermZero : crossEnergy sc.n (a τ') (a τ') = 0 := by rw [ha τ']; simp [crossEnergy]
    rw [hSelfTermZero, sub_zero] at hg
    rw [← Real.sqrt_sq (normOf_nonneg ((J τ').Y X))]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) hg)
  have hM : norm2 (w.sumVanishingWeights J X) ≤ sc.T * √(100 * sc.e * sc.T) := by
    unfold Setup2.sumVanishingWeights
    refine (norm_finset_box_sum_le w _ _).trans ?_
    refine (Finset.sum_le_sum fun τ' _ => hYNormUpper τ').trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hF : norm2 (partitionValue w.W Z) ≤ √sc.T := by
    rw [← Real.sqrt_sq (normOf_nonneg (partitionValue w.W Z)), normFromZero_partitionElement_sq hDataZ]
    exact Real.sqrt_le_sqrt ((ZeroEstimates.entropy_le_log_card hDataZ).trans hcard)
  have hEMulTPowLeOne : sc.e * sc.T ^ 8 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have hHundredLeTSq : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have key : 100 * sc.e * sc.T * sc.T ≤ (1 / sc.T ^ 2) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    calc 100 * sc.e * sc.T * sc.T * sc.T ^ (2 * 2) = 100 * (sc.e * sc.T ^ 6) := by ring
      _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 6) := mul_le_mul_of_nonneg_right hHundredLeTSq (by positivity)
      _ = sc.e * sc.T ^ 8 := by ring
      _ ≤ 1 := hEMulTPowLeOne
  have hs : √(100 * sc.e * sc.T) * √sc.T ≤ 1 / sc.T ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    calc √(100 * sc.e * sc.T * sc.T) ≤ √((1 / sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt key
      _ = 1 / sc.T ^ 2 := Real.sqrt_sq (by positivity)
  calc pairing2 (w.sumVanishingWeights J X) (partitionValue w.W Z) ≤ |pairing2 (w.sumVanishingWeights J X) (partitionValue w.W Z)| := le_abs_self _
    _ ≤ norm2 (w.sumVanishingWeights J X) * norm2 (partitionValue w.W Z) := abs_inner_le_norm_mul_norm _ _
    _ ≤ (sc.T * √(100 * sc.e * sc.T)) * √sc.T :=
        mul_le_mul hM hF (normOf_nonneg _) (by positivity)
    _ = sc.T * (√(100 * sc.e * sc.T) * √sc.T) := by ring
    _ ≤ sc.T * (1 / sc.T ^ 2) := mul_le_mul_of_nonneg_left hs hTPos.le
    _ = 1 / sc.T := by field_simp

end ZeroEstimates.Field.Quantitative2.ZeroProfileEstimates
