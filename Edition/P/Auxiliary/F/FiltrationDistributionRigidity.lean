/- Reading edition
Stepwise order makes the first joint coordinate at most the second almost everywhere.
A reversed first-moment bound then forces equal laws. If z.step (a+b) dominates x.step
a ⊓ y.step b and its first moment is at most the sum, z has the law of the sum.
-/

module

public import P.Auxiliary.F.FiltrationMomentsAndIndicators
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem ae_fst_le_snd {x y : Filtration2 L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂jointMeasure x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂jointMeasure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem distribution_eq_of_step_le_of_moment_ge {x y : Filtration2 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) : x.marginalMeasure = y.marginalMeasure := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[jointMeasure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_fst x y) (integrable_snd x y) (ae_fst_le_snd h)]
    refine le_antisymm (integral_mono_ae (integrable_fst x y) (integrable_snd x y) (ae_fst_le_snd h)) ?_
    rwa [← firstMoment_eq_integral_fst, ← firstMoment_eq_integral_snd]
  rw [← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y]
  exact Measure.map_congr eq

theorem sum_step_le {x y z : Filtration2 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [box_step_eq_iInf_iSup_inf, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem distribution_eq_map_add {x y z : Filtration2 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : z.marginalMeasure = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [← distribution_box, distribution_eq_of_step_le_of_moment_ge (sum_step_le h) (by rwa [firstMoment_box])]

end Filtration2
end AuxiliaryTheory
