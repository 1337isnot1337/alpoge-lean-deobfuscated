/- Reading edition
Bounds a pairing of window partition data from below by cut-out pairings of decreasing
profiles minus integrated profile gaps and an error proportional to the number of points.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition
public import P.AuxiliaryBounds.W.WindowPairingLowerBounds
public import P.AuxiliaryBounds.W.WindowPartitionLowerBound
public import P.AuxiliaryBounds.C.CellSlopeIntegralBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem windowPartition_pairing_lower_bound (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    (upperWeights reduceMap ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (reduceMap j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleInterval p, C m μ < A m μ → reduceMap j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, reduceMap j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ reduceMap j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (indexMap9 : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → SampleDomain → ZMod (p ^ n)), (∀ v ∈ N, IsAdaptedProjectiveBasis E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (blockMinGram p n (upperWeights (indexMap9 v) + reduceMap (indexMap9 v)) C +
            ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (reduceMap (indexMap9 v) m + ρ (indexMap9 v) m)) (ZeroEstimates.cut2 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (ρ (indexMap9 v) m)) (ZeroEstimates.cut2 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p - N.card * δ ≤
        ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p))
          (fun v => layeredDigitSum S n (upperWeights (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) (L (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) ⊞₂
            layeredDigitSum S n (reduceMap (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) (L' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) (partitionConeFiltration S n N' U A C E₁ E₂) := by
  obtain ⟨boundA, hBA⟩ := hA.2.1
  choose GaloisTransferData hBc using fun j => (hLowerWeights j).2.1
  set total : ℝ≥0 := ∑ j, GaloisTransferData j with hTotalDef
  have hLeTotal : ∀ j m μ, reduceMap j m μ ≤ total := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := GaloisTransferData) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (logMeasure p).real Set.univ with hLogEq7
  have hLambdaNonneg : 0 ≤ Λ := measureReal_nonneg
  have hOneLeCardNPrime : (1 : ℝ) ≤ N'.card := by exact_mod_cast (show 1 ≤ N'.card by omega)
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  have hInvCardNPrimeLeOne : (N'.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeCardNPrime
  set errorCoefficient : ℝ := (1 + 4 * n) * (p ^ 2 + boundA * p) + (2 * n + 3) * boundA * p ^ 2 with hCoeffDef
  set totalErrorBound : ℝ := n * (total * p * Λ + errorCoefficient * Λ) with hCodeBitDef
  have hErrorBoundNonneg : 0 ≤ totalErrorBound := by positivity
  refine ⟨δ / (totalErrorBound + 1), by positivity, fun δ' hDeltaPrimeNonneg hDeltaPrimeLe ι _ U hU N hNN' indexMap9 L L' hLAuxiliary => ?_⟩
  have hDeltaPrimeMulLeDelta : δ' * totalErrorBound ≤ δ := by
    calc δ' * totalErrorBound ≤ δ / (totalErrorBound + 1) * totalErrorBound := mul_le_mul_of_nonneg_right hDeltaPrimeLe hErrorBoundNonneg
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  have hφ := correctedLowerProfile_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have hWindowBounds : ∀ μ ∈ admissibleInterval p, 1 < μ ∧ μ < p := fun μ hμ => by
    rw [hW.1 p] at hμ
    exact hμ
  have hWindowMeasurable : MeasurableSet (admissibleInterval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hinv : ∀ v, Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 (K := PrimeFieldClosure p) p v) = v := fun v =>
    Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective v
  unfold partitionConeFiltration
  refine le_trans ?_ ((cone_family_properties S hW hN' hE hU.1 hU.2.1 hUI (cellSlope n U A C) hγ hφ).2.2.2
    (N.map (embed2 (K := PrimeFieldClosure p) p)) _)
  set lowerFactor : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with hRetentionDef
  set indexedWeight : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    blockMinGram p n (upperWeights (indexMap9 v) + reduceMap (indexMap9 v)) (prefixProfile q.1 (indicatorWeight (U q.2))) +
      weightInner p (ZeroEstimates.cut2 p (reduceMap (indexMap9 v) q.1)) (indicatorWeight (U q.2)) +
      ((⨅ μ : U q.2, ρ (indexMap9 v) q.1 μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U q.2)) * lowerFactor with hWeightedIntegralDef
  have hIndexPairs : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (cellSlope n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, indexedWeight v q - weightInner p (indicatorWeight (U q.2)) (indicatorWeight (U q.2))) ≤
        (cellSlope n U A C q.1 q.2 : ℝ) * ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p))
          (fun v => layeredDigitSum S n (upperWeights (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))
              (L (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) ⊞₂
            layeredDigitSum S n (reduceMap (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))
              (L' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ cellSlope n U A C m i from zero_le) with h0 | hWeightPos7
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold ProjectiveFiltration.filtrationScore
    rw [Finset.sum_map]
    have hLocalEstimate := averaged_filtration_degree_le S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ weightInner p (indicatorWeight (U i)) (indicatorWeight (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have hLocalTermLeDiagonal : (averagedProjectiveFiltration S n N' (U i) m E₁ E₂).degree4 ≤ weightInner p (indicatorWeight (U i)) (indicatorWeight (U i)) := by
      refine hLocalEstimate.trans ?_
      nlinarith
    have hWitness : ∀ v ∈ N, indexedWeight v (m, i) ≤ ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v)
        (layeredDigitSum S n (upperWeights (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 (K := PrimeFieldClosure p) p v))))
            (L (Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 (K := PrimeFieldClosure p) p v))) ⊞₂
          layeredDigitSum S n (reduceMap (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 (K := PrimeFieldClosure p) p v))))
            (L' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 (K := PrimeFieldClosure p) p v))))
        (averagedProjectiveFiltration S n N' (U i) m E₁ E₂) := by
      intro v hWitness
      rw [hinv v]
      obtain ⟨lo, hlo, hLoCondition⟩ := hU.2.2.2.1 i
      refine projective_indicator_estimate S hW hN' hE (hU.1 i) (hUI i) hlo hDeltaPrimeNonneg.le hLoCondition hm
        (Finset.disjoint_left.1 hNN' hWitness) (hLAuxiliary v hWitness) (haJ _) (hLowerWeights _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine hLowerAddRhoLeUpper _ m μ (hUI i hμ) ?_
        have h1 := cellSlope_mul_le (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < cellSlope n U A C m i * μ.toNNReal :=
          mul_pos hWeightPos7 (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases hRhoCases (indexMap9 v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum hWitness
    simp only [indexedWeight] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, blockMinGram p n (upperWeights (indexMap9 v) + reduceMap (indexMap9 v)) (correctedLowerProfile n U A C) ≤
      ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p))
          (fun v => layeredDigitSum S n (upperWeights (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))
              (L (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) ⊞₂
            layeredDigitSum S n (reduceMap (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))
              (L' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))
        (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (pairedCone S n (correctedLowerProfile n U A C) (correctedLowerProfile n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [ProjectiveFiltration.filtrationScore_constantLift, Finset.sum_map]
    refine Finset.sum_le_sum fun v hWitness => ?_
    simp only [hinv v]
    have h := frame_gram_lower_bound S (haJ (indexMap9 v)) (hLowerWeights (indexMap9 v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (hLAuxiliary v hWitness)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (upperWeights (indexMap9 v) m ⊓ reduceMap (indexMap9 v) m))
        (ZeroEstimates.cut2 p (correctedLowerProfile n U A C m - correctedLowerProfile n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [weightInner, ZeroEstimates.cut2]
    linarith
  have hPointwiseEstimate : ∀ v ∈ N,
      blockMinGram p n (upperWeights (indexMap9 v) + reduceMap (indexMap9 v)) C +
          ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (reduceMap (indexMap9 v) m + ρ (indexMap9 v) m)) (ZeroEstimates.cut2 p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (ρ (indexMap9 v) m)) (ZeroEstimates.cut2 p (A m - C m)) ≤
        blockMinGram p n (upperWeights (indexMap9 v) + reduceMap (indexMap9 v)) (correctedLowerProfile n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cellSlope n U A C q.1 q.2 : ℝ) * indexedWeight v q + δ :=
    fun v _ => window_partition_lower_bound hW hA hC hAC hBA hLeTotal hρ hDeltaPrimeNonneg.le hU (indexMap9 v) (haJ (indexMap9 v)) (hLowerWeights (indexMap9 v)) hε0 hInvCardNPrimeLeOne hDeltaPrimeMulLeDelta
  have hSumEstimate := cellSlope_sum_le_integral hW hA hC hAC hU
  have hsum := Finset.sum_le_sum hIndexPairs
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (cellSlope n U A C q.1 q.2 : ℝ) * indexedWeight v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cellSlope n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, indexedWeight v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have hSumLe2 := Finset.sum_le_sum hPointwiseEstimate
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at hSumLe2
  linarith

end ZeroEstimates.Cone.WindowPartition
