/- Reading edition
Shows cutting leaves profiles supported in (1,p) unchanged and rewrites integrals against
the logarithmic measure as integrals over (0,∞), identifying place and pair sums with
their idealized counterparts.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem cut_eq_self_of_support (hW : StandardWindowConventions) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    cut2 p γ = γ := by
  funext μ
  unfold cut2
  rw [hW.1 p]
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · exact Set.indicator_of_mem hμ γ
  · rw [Set.indicator_of_notMem hμ]
    by_contra h
    exact hμ (hs μ (Ne.symm h))

theorem integral_logMeasure_eq2 {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂PrimeCoordinates.logMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : PrimeCoordinates.logMeasure p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem setIntegral_Ico_inv_eq_Ioi_div {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1), div_eq_inv_mul]
  · simp only [Set.indicator, hf μ hμ, mul_zero, zero_div, ite_self]

theorem setIntegral_Ioo_eq_Ioi {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ioo (1 : ℝ) p, f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1)]
  · simp only [Set.indicator, hf μ hμ, ite_self]

theorem placeSums_eq_of_support (hW : StandardWindowConventions) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsDecreasingProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sumConeSelfPairings p n b = selfPairingSum n b ∧ coneMassSum p n b = profileMassSum n b := by
  have hc : ∀ α m, cut2 p (b α m) = b α m := fun α m => cut_eq_self_of_support hW (hs α m)
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := by
    intro α m μ hμ
    by_contra h
    exact hμ (hs α m μ h)
  refine ⟨?_, ?_⟩
  · unfold sumConeSelfPairings selfPairingSum Cone.blockMinGram crossEnergy
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, AuxiliaryTheory.CoordinateModels.weightInner, integral_logMeasure_eq2]
    refine setIntegral_Ico_inv_eq_Ioi_div fun μ hμ => ?_
    simp [hz α m μ hμ]
  · unfold coneMassSum profileMassSum Cone.mass2 totalWeight5
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, AuxiliaryTheory.CoordinateModels.weightMass, integral_logMeasure_eq2]
    refine setIntegral_Ico_inv_eq_Ioi_div fun μ hμ => ?_
    simp [hz α m μ hμ]

theorem pairSum_eq_of_support (hW : StandardWindowConventions) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : IsDecreasingProfile n a)
    (hc : IsDecreasingProfile n c) (has_transfer : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    windowedProfileGap p n a c = positiveProfileGap n a c := by
  unfold windowedProfileGap positiveProfileGap
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p]
  refine setIntegral_Ioo_eq_Ioi fun μ hμ => ?_
  have h1 : a m μ = 0 := by
    by_contra h
    exact hμ (has_transfer m μ h)
  have h2 : c m μ = 0 := by
    by_contra h
    exact hμ (hcs m μ h)
  simp [h1, h2]

end ZeroEstimates
