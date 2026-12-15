/- Reading edition
Identifies sums of layer indicators with the indicator of a single interval (β·e^{i0η},
β·e^{i1η}], expresses the band indicator profile as this sum, and proves measurability.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.ZeroEstimates.L.LogarithmicWindowMollifier

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace BandIndicatorLemmas

theorem sum_indicator_layers_eq_Ioc (g : ExtendedGridPoint) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ∑ i ∈ Finset.Ico i₀ i₁, (g.windowBand i).indicator (fun _ => (1 : ℝ)) μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  induction i₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    have hle : ∀ a b : ℝ, a ≤ b → g.β * Real.exp (a * g.η) ≤ g.β * Real.exp (b * g.η) := fun a b hab =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab g.eta_pos.le)) g.beta_pos.le
    have h1 := hle i₀ n (by exact_mod_cast hn)
    have h2 := hle n (n + 1) (by linarith)
    have hu : Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (n * g.η)) ∪ g.windowBand n =
        Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η)) := by
      unfold ExtendedGridPoint.windowBand; push_cast; exact Set.Ioc_union_Ioc_eq_Ioc h1 h2
    rw [← hu, Set.indicator_union_of_disjoint]
    unfold ExtendedGridPoint.windowBand
    exact Set.Ioc_disjoint_Ioc_of_le le_rfl

theorem le_floor_log_iff (g : ExtendedGridPoint) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ((g.bandIndicatorProfile i₀ i₁ 0 μ : ℝ≥0) : ℝ) =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  rw [← sum_indicator_layers_eq_Ioc g h]
  simp only [ExtendedGridPoint.bandIndicatorProfile, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.windowBand i <;> simp [Set.indicator, hi]

theorem leftLeaf_le_one {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / β) / h⌋ ↔ β * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ hβ), le_div_iff₀ hβ, mul_comm]

theorem measurable_logWindowWeight (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logWindowWeight e η h β j₁ j₂) := by
  unfold logWindowWeight
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have h1 : Measurable fun μ : ℝ => ⌊Real.log (μ / β) / h⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h)
  exact (measurable_of_countable (normalizedWindowSum e η h j₁ j₂)).comp h1

theorem bandIndicator_eq_sum (g : ExtendedGridPoint) (i₀ i₁ : ℕ) (μ : ℝ) :
    ((g.bandIndicatorProfile i₀ i₁ 0 μ : ℝ≥0) : ℝ) = ∑ i ∈ Finset.Ico i₀ i₁, (g.windowBand i).indicator (fun _ => (1 : ℝ)) μ := by
  simp only [ExtendedGridPoint.bandIndicatorProfile, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.windowBand i <;> simp [Set.indicator, hi]

theorem measurable_bandIndicatorProfile (g : ExtendedGridPoint) (i₀ i₁ : ℕ) :
    Measurable fun μ => ((g.bandIndicatorProfile i₀ i₁ 0 μ : ℝ≥0) : ℝ) := by
  simp_rw [bandIndicator_eq_sum]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

end BandIndicatorLemmas
end ZeroEstimates
