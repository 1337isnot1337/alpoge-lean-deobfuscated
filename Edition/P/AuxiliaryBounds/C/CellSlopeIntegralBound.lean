/- Reading edition
Shows that, for a fine window partition, the weighted sum of cell slopes times log masses
is bounded by the integrals of μ times the profile gaps over the admissible window.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition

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

theorem cellSlope_sum_le_integral (hW : StandardWindowConventions) (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' f U) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (cellSlope n U A C q.1 q.2 : ℝ) * weightInner p (indicatorWeight (U q.2)) (indicatorWeight (U q.2)) ≤
      ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
  have : IsFiniteMeasure (logMeasure p) := by
    constructor
    unfold logMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
          setLIntegral_mono' measurableSet_Ico fun a ha => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
      _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
      _ < ⊤ := by simp [Real.volume_Ico]
  obtain ⟨hUMeasurable, hUAux, hUc, hUNondeg, -⟩ := hU
  have hUI : ∀ i, U i ⊆ admissibleInterval p := fun i => hUc ▸ Set.subset_iUnion U i
  have hUPosBounded : ∀ i, ∃ M : ℝ, ∀ μ ∈ U i, 0 < μ ∧ μ ≤ M := by
    intro i
    obtain ⟨lo, hlo, hsub⟩ := hUNondeg i
    exact ⟨(1 + δ') * lo, fun μ hμ => ⟨lt_of_lt_of_le hlo (hsub hμ).1, (hsub hμ).2⟩⟩
  obtain ⟨hAMeasurable, ⟨boundA, hBA⟩, -, -⟩ := hA
  obtain ⟨hCMeasurable, ⟨boundC, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (U i) (logMeasure p) := by
    intro m i
    obtain ⟨M, hM⟩ := hUPosBounded i
    refine (integrable_const (((boundA : ℝ) + boundC) * M)).mono'
      (((hAMeasurable m).coe_nnreal_real.sub (hCMeasurable m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (hUMeasurable i) fun μ hμ => ?_)
    obtain ⟨hμ0, hMuLeM⟩ := hM μ hμ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ0]
    have h1 : |(A m μ : ℝ) - C m μ| ≤ (boundA : ℝ) + boundC := by
      rw [abs_le]
      have a1 : (A m μ : ℝ) ≤ boundA := NNReal.coe_le_coe.2 (hBA m μ)
      have a2 : (C m μ : ℝ) ≤ boundC := NNReal.coe_le_coe.2 (hBC m μ)
      have a3 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have hCNonneg : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      constructor <;> linarith
    exact mul_le_mul h1 hMuLeM hμ0.le (by positivity)
  have hWeightedTermLe : ∀ m ∈ Finset.range n, ∀ i, (cellSlope n U A C m i : ℝ) * weightInner p (indicatorWeight (U i)) (indicatorWeight (U i)) ≤
      ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
    intro m hm i
    rw [Finset.mem_range] at hm
    unfold weightInner
    rw [← integral_const_mul, ← integral_indicator (hUMeasurable i)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) ?_
      (Filter.Eventually.of_forall fun μ => ?_)
    · rw [integrable_indicator_iff (hUMeasurable i)]
      exact hgi m i
    · by_cases hμ : μ ∈ U i
      · have hpos := ((hUPosBounded i).choose_spec μ hμ).1
        rw [Set.indicator_of_mem hμ]
        simp only [indicatorWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hpos.le]
        have h2 : (cellSlope n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
          have h1 := NNReal.coe_le_coe.2 (cellSlope_mul_le (A := A) (C := C) hm hμ hpos)
          rwa [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hμ)).1] at h1
        calc (cellSlope n U A C m i : ℝ) * (μ * μ) = (cellSlope n U A C m i : ℝ) * μ * μ := by ring
          _ ≤ ((A m μ : ℝ) - C m μ) * μ := mul_le_mul_of_nonneg_right h2 hpos.le
      · rw [Set.indicator_of_notMem hμ]
        simp [indicatorWeight, Set.indicator_of_notMem hμ]
  calc ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (cellSlope n U A C q.1 q.2 : ℝ) * weightInner p (indicatorWeight (U q.2)) (indicatorWeight (U q.2))
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ∫ μ in U q.2, ((A q.1 μ : ℝ) - C q.1 μ) * μ ∂logMeasure p :=
        Finset.sum_le_sum fun q hq => hWeightedTermLe q.1 (Finset.mem_product.1 hq).1 q.2
    _ = ∑ m ∈ Finset.range n, ∑ i, ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := Finset.sum_product _ _ _
    _ = ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← integral_iUnion_fintype hUMeasurable hUAux fun i => hgi m i, hUc]

end ZeroEstimates.Cone.WindowPartition
