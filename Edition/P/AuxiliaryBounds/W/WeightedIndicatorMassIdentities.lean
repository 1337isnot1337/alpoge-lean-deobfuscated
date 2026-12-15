/- Reading edition
Proves weighted indicator sums vanish off the admissible window, are integrable with
explicit log integrals, and computes masses and cut distances of profiles perturbed by
such sums.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.C.ConeFamilyGramComparison
public import P.AuxiliaryBounds.B.BlockMinGramLinearity
public import P.AuxiliaryBounds.M.MeasurablePiecewiseProfileRefinement
public import P.AuxiliaryBounds.C.ConePairingLowerBounds
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.C.ConeFibreInterpolationTransfer
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.AuxiliaryBounds.D.DyadicWindowApproximation
public import P.AuxiliaryBounds.P.PairingBoxLowerBoundExistence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.AuxiliaryBounds.L.LocalPairingLowerBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.PairingLowerBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : SampleDomain → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : SampleDomain → ZMod (p ^ n)}

section Estimates24

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem weightedIndicatorSum_eq_zero_outside (hUI : ∀ i, U i ⊆ admissibleInterval p) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∉ admissibleInterval p) :
    weightedIndicatorSum2 U γ m μ = 0 := by
  simp [weightedIndicatorSum2, torusConjugate_of_not_mem_window (hUI _) hμ]

theorem integrable_weightedIndicatorSum (hW : StandardWindowConventions) (hUMeasurable2 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ admissibleInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) :
    Integrable (fun μ => (weightedIndicatorSum2 U γ m μ : ℝ)) (logMeasure p) ∧
      weightMass p (weightedIndicatorSum2 U γ m) = ∑ i, (γ m i : ℝ) * weightMass p (indicatorWeight (U i)) := by
  have he : (fun μ => (weightedIndicatorSum2 U γ m μ : ℝ)) = fun μ => ∑ i, (γ m i : ℝ) * (indicatorWeight (U i) μ : ℝ) := by
    funext μ; simp [weightedIndicatorSum2]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (integrable_torusConjugate hW (hUMeasurable2 i) (hUI i)).const_mul _
  · unfold weightMass
    rw [he, integral_finsetSum _ fun i _ => (integrable_torusConjugate hW (hUMeasurable2 i) (hUI i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem sum_filter_lt_eq (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), X m = ∑ m ∈ Finset.range n, (m : ℝ) * X m := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun m => Finset.range m)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro j m
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hm, hjm⟩; exact ⟨hjm, hm⟩
    · rintro ⟨hjm, hm⟩; exact ⟨by omega, hm, hjm⟩

theorem mass_add_weightedIndicator (hW : StandardWindowConventions) (hUMeasurable2 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ admissibleInterval p) (γ : ℕ → ι → ℝ≥0)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : IsDecreasingProfile n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ admissibleInterval p, tailProfile n U γ φ m μ + e * weightedIndicatorSum2 U γ m μ = C m μ) :
    mass2 p n C = mass2 p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * weightMass p (weightedIndicatorSum2 U γ m) := by
  obtain ⟨hPhiCondition, ⟨B, hB⟩, -, -⟩ := hφ
  have hj : ∀ j, weightMass p (ZeroEstimates.cut2 p (C j)) = weightMass p (ZeroEstimates.cut2 p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), weightMass p (weightedIndicatorSum2 U γ m) + e * weightMass p (weightedIndicatorSum2 U γ j) := by
    intro j
    have hf : (fun μ => (ZeroEstimates.cut2 p (C j) μ : ℝ)) = fun μ => ((ZeroEstimates.cut2 p (φ j) μ : ℝ) +
        ∑ m ∈ (Finset.range n).filter (j < ·), (weightedIndicatorSum2 U γ m μ : ℝ)) + e * (weightedIndicatorSum2 U γ j μ : ℝ) := by
      funext μ
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
        rw [← hC j μ hμ]
        simp [tailProfile]
      · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, weightedIndicatorSum_eq_zero_outside hUI γ _ hμ]
    have hi1 := integrable_cut_of_bounded_on_window (p := p) (hPhiCondition j) (C := B) fun μ _ => hB j μ
    have hTailSumIntegrable : Integrable (fun μ => ∑ m ∈ (Finset.range n).filter (j < ·), (weightedIndicatorSum2 U γ m μ : ℝ)) (logMeasure p) :=
      integrable_finsetSum _ fun m _ => (integrable_weightedIndicatorSum hW hUMeasurable2 hUI γ m).1
    have h3 := (integrable_weightedIndicatorSum hW hUMeasurable2 hUI γ j).1.const_mul (e : ℝ)
    unfold weightMass
    rw [hf]
    calc ∫ μ, ((ZeroEstimates.cut2 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (weightedIndicatorSum2 U γ m μ : ℝ) +
            e * (weightedIndicatorSum2 U γ j μ : ℝ)) ∂logMeasure p
        = ∫ μ, ((ZeroEstimates.cut2 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (weightedIndicatorSum2 U γ m μ : ℝ)) ∂logMeasure p +
            ∫ μ, e * (weightedIndicatorSum2 U γ j μ : ℝ) ∂logMeasure p := integral_add (hi1.add hTailSumIntegrable) h3
      _ = _ := by
        rw [integral_add hi1 hTailSumIntegrable, integral_finsetSum _ fun m _ => (integrable_weightedIndicatorSum hW hUMeasurable2 hUI γ m).1,
          integral_const_mul]
  unfold ZeroEstimates.Cone.mass2
  simp only [hj, Finset.sum_add_distrib, sum_filter_lt_eq, ← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem logIntegral_cut_eq (hUI : ∀ i, U i ⊆ admissibleInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ admissibleInterval p, c * weightedIndicatorSum2 U γ m μ = g μ) :
    weightMass p (ZeroEstimates.cut2 p g) = c * weightMass p (weightedIndicatorSum2 U γ m) := by
  have hf : (fun μ => (ZeroEstimates.cut2 p g μ : ℝ)) = fun μ => (c : ℝ) * (weightedIndicatorSum2 U γ m μ : ℝ) := by
    funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, ← hg μ hμ, NNReal.coe_mul]
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, weightedIndicatorSum_eq_zero_outside hUI γ _ hμ]
  unfold weightMass
  rw [hf, integral_const_mul]

theorem cutDist_min_le (hW : StandardWindowConventions) (hUMeasurable2 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ admissibleInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ admissibleInterval p, c * weightedIndicatorSum2 U γ m μ = g μ) (t : ℝ≥0) {hi : ι → ℝ}
    (hUpper32 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i) :
    weightInner p (ZeroEstimates.cut2 p g) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) ≤
      c * ∑ i, (γ m i : ℝ) * ((min t (hi i).toNNReal : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U i)) := by
  set w : ℝ → ℝ := fun μ => (ZeroEstimates.cut2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) with hw
  have hWMeasurable : Measurable w :=
    measurable_coe_nnreal_real.comp ((measurable_const.min measurable_real_toNNReal).indicator measurableSet_admissibleWindow)
  have hwb : ∀ μ, 0 ≤ w μ ∧ w μ ≤ t := fun μ => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [hw, ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [hw, ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have hf : (fun μ => (ZeroEstimates.cut2 p g μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ)) =
      fun μ => (c : ℝ) * ∑ i, (γ m i : ℝ) * ((indicatorWeight (U i) μ : ℝ) * w μ) := by
    funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [hw]
      rw [show (ZeroEstimates.cut2 p g μ : ℝ) = g μ by simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ], ← hg μ hμ]
      simp only [weightedIndicatorSum2, NNReal.coe_mul, NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp [hw, ZeroEstimates.cut2, Set.indicator_of_notMem hμ, torusConjugate_of_not_mem_window (hUI _) hμ]
  have hint : ∀ i, Integrable (fun μ => (indicatorWeight (U i) μ : ℝ) * w μ) (logMeasure p) := fun i =>
    integrable_logMeasure_of_bounded (p := p) ((measurable_coe_nnreal_real.comp (measurable_torusConjugate (hUMeasurable2 i))).mul hWMeasurable) (p * t) fun μ => by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg (hwb μ).1]
      exact mul_le_mul (torusConjugate_le hW (hUI i) μ) (hwb μ).2 (hwb μ).1 (Nat.cast_nonneg p)
  unfold weightInner
  rw [hf, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c.2
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (γ m i).2
  unfold weightMass
  rw [← integral_const_mul]
  refine integral_mono (hint i) ((integrable_torusConjugate hW (hUMeasurable2 i) (hUI i)).const_mul _) fun μ => ?_
  by_cases hμ : μ ∈ U i
  · have hUIAtMu := hUI i hμ
    have hμ0 : 0 ≤ μ := by linarith [hUIAtMu.1]
    simp only [hw, ZeroEstimates.cut2, Set.indicator_of_mem hUIAtMu, indicatorWeight, Set.indicator_of_mem hμ, NNReal.coe_min,
      Real.coe_toNNReal _ hμ0]
    have h1 : min (t : ℝ) μ ≤ min (t : ℝ) ((hi i).toNNReal : ℝ) :=
      min_le_min_left _ ((hUpper32 i μ hμ).trans (Real.le_coe_toNNReal _))
    nlinarith
  · simp [indicatorWeight, Set.indicator_of_notMem hμ]

end Estimates24

end ZeroEstimates.PairingLowerBounds
