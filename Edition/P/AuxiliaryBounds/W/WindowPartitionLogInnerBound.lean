/- Reading edition
Bounds the log inner product of a cut-out profile with a difference of profiles by a
weighted sum over a fine window partition plus a small error term.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition
public import P.AuxiliaryBounds.D.DyadicWindowApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem log_inner_le_partition_sum (hW : StandardWindowConventions) (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (hDeltaNonneg10 : 0 ≤ δ') {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    weightInner p (ZeroEstimates.cut2 p g) (ZeroEstimates.cut2 p (A m - C m)) ≤
      ∑ i, (cellSlope n U A C m i : ℝ) * weightInner p (ZeroEstimates.cut2 p g) (indicatorWeight (U i)) +
        δ' * (B * p * (logMeasure p).real Set.univ) := by
  classical
  have : IsFiniteMeasure (logMeasure p) := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure3
  obtain ⟨hMeasSet, hUAux, hUc, -, hSpanEq⟩ := hU
  have hWindowEq : admissibleInterval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hWindowMeasurable : MeasurableSet (admissibleInterval p) := by rw [hWindowEq]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ admissibleInterval p := fun i => (Set.subset_iUnion U i).trans hUc.le
  obtain ⟨boundB, hBA⟩ := hA.2.1
  have hCutWeightLe : ∀ (γ : ℝ → ℝ≥0) μ, ZeroEstimates.cut2 p γ μ ≤ γ μ := by
    intro γ μ
    unfold ZeroEstimates.cut2
    by_cases h : μ ∈ admissibleInterval p
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hTorusLeP : ∀ i μ, (indicatorWeight (U i) μ : ℝ) ≤ p := by
    intro i μ
    unfold indicatorWeight
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [hWindowEq] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have hCutGMeasurable : Measurable fun μ => (ZeroEstimates.cut2 p g μ : ℝ) := (hg.indicator hWindowMeasurable).coe_nnreal_real
  have hCutDiffMeasurable : Measurable fun μ => (ZeroEstimates.cut2 p (A m - C m) μ : ℝ) :=
    ((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator hWindowMeasurable).coe_nnreal_real
  have mU : ∀ i, Measurable fun μ => (indicatorWeight (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (hMeasSet i)).coe_nnreal_real
  have iL : Integrable (fun μ => (ZeroEstimates.cut2 p g μ : ℝ) * (ZeroEstimates.cut2 p (A m - C m) μ : ℝ)) (logMeasure p) := by
    refine (integrable_const ((B : ℝ) * boundB)).mono' (hCutGMeasurable.mul hCutDiffMeasurable).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (ZeroEstimates.cut2 p g μ : ℝ) ≤ B := by exact_mod_cast (hCutWeightLe g μ).trans (hB μ)
    have h2 : (ZeroEstimates.cut2 p (A m - C m) μ : ℝ) ≤ boundB := by
      exact_mod_cast (hCutWeightLe _ μ).trans (tsub_le_self.trans (hBA m μ))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have iU : ∀ i, Integrable (fun μ => (ZeroEstimates.cut2 p g μ : ℝ) * (indicatorWeight (U i) μ : ℝ)) (logMeasure p) := by
    intro i
    refine (integrable_const ((B : ℝ) * p)).mono' (hCutGMeasurable.mul (mU i)).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (ZeroEstimates.cut2 p g μ : ℝ) ≤ B := by exact_mod_cast (hCutWeightLe g μ).trans (hB μ)
    exact mul_le_mul h1 (hTorusLeP i μ) (by positivity) (by positivity)
  have key : ∀ μ, (ZeroEstimates.cut2 p g μ : ℝ) * (ZeroEstimates.cut2 p (A m - C m) μ : ℝ) ≤
      ∑ i, (cellSlope n U A C m i : ℝ) * ((ZeroEstimates.cut2 p g μ : ℝ) * (indicatorWeight (U i) μ : ℝ)) + δ' * (B * p) := by
    intro μ
    by_cases hμ : μ ∈ admissibleInterval p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [hWindowEq] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsum : ∑ j, (cellSlope n U A C m j : ℝ) * ((ZeroEstimates.cut2 p g μ : ℝ) * (indicatorWeight (U j) μ : ℝ)) =
          (cellSlope n U A C m i : ℝ) * ((g μ : ℝ) * μ) := by
        rw [Finset.sum_eq_single i]
        · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, indicatorWeight, Set.indicator_of_mem hi,
            Real.coe_toNNReal _ hμ0.le]
        · intro j _ hj
          have hj' : μ ∉ U j := fun h => Set.disjoint_left.1 (hUAux hj) h hi
          simp only [indicatorWeight, Set.indicator_of_notMem hj', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hCA := (hAC m μ hμ).1
      have hL : (ZeroEstimates.cut2 p g μ : ℝ) * (ZeroEstimates.cut2 p (A m - C m) μ : ℝ) =
          (g μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      rw [hL]
      have hw : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ (cellSlope n U A C m i : ℝ) := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [cellSlope, if_pos hm, NNReal.coe_iInf]
        refine le_ciInf fun x => ?_
        obtain ⟨x, hx⟩ := x
        have hxI := hUI i hx
        have hx' := hxI
        rw [hWindowEq] at hx'
        have hx0 : 0 < x := by linarith [hx'.1]
        have hACLeft := (hAC m x hxI).1
        have ho := hSpanEq (Sum.inl ⟨m, hm⟩) i μ hi x hx
        simp only [windowProfileFamily, Sum.elim_inl, Set.indicator_of_mem hμ,
          Set.indicator_of_mem hxI] at ho
        rw [NNReal.coe_div, NNReal.coe_sub hACLeft, Real.coe_toNNReal _ hx0.le]
        linarith [(abs_le.1 ho).2]
      have hgB : (g μ : ℝ) ≤ B := by exact_mod_cast hB μ
      have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
      have hdiff : (A m μ : ℝ) - C m μ ≤ ((cellSlope n U A C m i : ℝ) + δ') * μ :=
        (div_le_iff₀ hμ0).1 (by linarith)
      have hgp : (g μ : ℝ) * μ ≤ B * p := mul_le_mul hgB hμ'.2.le hμ0.le (by positivity)
      have hδ2 := mul_le_mul_of_nonneg_left hgp hDeltaNonneg10
      calc (g μ : ℝ) * ((A m μ : ℝ) - C m μ)
          ≤ (g μ : ℝ) * (((cellSlope n U A C m i : ℝ) + δ') * μ) :=
            mul_le_mul_of_nonneg_left hdiff hg0
        _ = (cellSlope n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * ((g μ : ℝ) * μ) := by ring
        _ ≤ (cellSlope n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * (B * p) := by linarith
    · have h0 : ZeroEstimates.cut2 p g μ = 0 := by simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
      simp only [h0, NNReal.coe_zero, zero_mul,  mul_zero, Finset.sum_const_zero, zero_add]
      exact mul_nonneg hDeltaNonneg10 (by positivity)
  have hSumIntegrable : Integrable (fun μ => ∑ i, (cellSlope n U A C m i : ℝ) *
      ((ZeroEstimates.cut2 p g μ : ℝ) * (indicatorWeight (U i) μ : ℝ))) (logMeasure p) :=
    integrable_finsetSum _ fun i _ => (iU i).const_mul _
  unfold weightInner
  calc ∫ μ, (ZeroEstimates.cut2 p g μ : ℝ) * (ZeroEstimates.cut2 p (A m - C m) μ : ℝ) ∂logMeasure p
      ≤ ∫ μ, (∑ i, (cellSlope n U A C m i : ℝ) * ((ZeroEstimates.cut2 p g μ : ℝ) * (indicatorWeight (U i) μ : ℝ)) +
          δ' * (B * p)) ∂logMeasure p := integral_mono iL (hSumIntegrable.add (integrable_const _)) key
    _ = _ := by
        rw [integral_add hSumIntegrable (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _,
          integral_const]
        simp only [integral_const_mul, smul_eq_mul]
        ring

end ZeroEstimates.Cone.WindowPartition
