/- Reading edition
Under a standard admissible window and an energy relation for the profile, shows that the
cut-out profile divided by l minus (2 − η/2) equals η times a rescaled auxiliary function.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.N.NormalizedAsymmetricTentWeight

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

theorem cut_out_div_sub_eq_energy_profile {p : ℕ} (hWindowEq3 : AuxiliaryTheory.CoordinateModels.admissibleInterval p = Set.Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (hEtaLe10 : η ≤ 1 / 5) (hl : 2 ≤ l) (hTwoLLeP : 2 * l ≤ p) {weight10 : ℝ → ℝ≥0}
    (h6 : ∀ μ ∈ Set.Ico 1 (p : ℝ), weight10 μ - PrimeCoordinates.doubleLowerThreshold η l = PrimeCoordinates.energy η l μ) (μ : ℝ) :
    cut2 p weight10 μ / l.toNNReal - (2 - η / 2).toNNReal = (η * normalizedTent η (μ / l)).toNNReal := by
  have hlPos : 0 < l := by linarith
  by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
  · have hc : cut2 p weight10 μ = weight10 μ := by
      unfold cut2
      rw [hWindowEq3, Set.indicator_of_mem hμ]
    rw [hc]
    have h := h6 μ ⟨hμ.1.le, hμ.2⟩
    have hr := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [NNReal.coe_sub_def, PrimeCoordinates.doubleLowerThreshold] at hr
    rw [weight_eq_scaled_normalized_tent hη hlPos μ, Real.coe_toNNReal _ (mul_nonneg hlPos.le (by linarith) : (0 : ℝ) ≤ l * (2 - η / 2))] at hr
    apply NNReal.eq
    rw [NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal _ hlPos.le,
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 - η / 2),
      Real.coe_toNNReal _ (mul_nonneg hη.le (normalized_tent_nonneg hη _))]
    have e : (weight10 μ : ℝ) / l - (2 - η / 2) = ((weight10 μ : ℝ) - l * (2 - η / 2)) / l := by
      field_simp
    have e2 : max (((weight10 μ : ℝ) - l * (2 - η / 2)) / l) 0 = max ((weight10 μ : ℝ) - l * (2 - η / 2)) 0 / l := by
      rw [← max_div_div_right hlPos.le, zero_div]
    rw [e, e2, hr]
    field_simp
  · have hc : cut2 p weight10 μ = 0 := by
      unfold cut2
      rw [hWindowEq3, Set.indicator_of_notMem hμ]
    rw [hc, zero_div, zero_tsub]
    have ht : normalizedTent η (μ / l) = 0 := by
      apply normalized_tent_eq_zero_outside
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hμ
      rcases hμ with h | h
      · left
        rw [div_le_iff₀ hlPos]
        nlinarith
      · right
        rw [le_div_iff₀ hlPos]
        nlinarith
    rw [ht, mul_zero, Real.toNNReal_zero]

end ZeroEstimates
