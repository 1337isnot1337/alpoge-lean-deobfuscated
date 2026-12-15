/- Reading edition
Shows that cutting out an admissible weight preserves its weighted support on a
nondegenerate variable when the resulting weight is also admissible.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem WeightedSupportData.weighted_support_cut_out_eq {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportData W) (hp : 3 ≤ p)
    (hWindowEq4 : AuxiliaryTheory.CoordinateModels.admissibleInterval p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hCutAdmissible2 : isAdmissibleWeight p (cut2 p γ))
    {e : SampleDomain → ZMod p} (he : Uniform2 e) : D.digitCone (cut2 p γ) e = D.digitCone γ e := by
  refine D.congr hCutAdmissible2 hγ he ?_
  have h1 : D.m {1} = 0 := by
    rw [D.measure_eq_log_measure hp]
    unfold logMeasure
    rw [withDensity_apply _ (measurableSet_singleton 1)]
    apply setLIntegral_measure_zero
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h2 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.measure_finite_support_and_mass.2.1
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro μ hμ
  simp only [Set.mem_setOf_eq] at hμ
  by_contra hc
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or, not_not] at hc
  apply hμ
  unfold cut2
  have hm : μ ∈ Set.Ioo 1 (p : ℝ) := ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hc.1), hc.2.2⟩
  rw [hWindowEq4, Set.indicator_of_mem hm]

end ZeroEstimates
