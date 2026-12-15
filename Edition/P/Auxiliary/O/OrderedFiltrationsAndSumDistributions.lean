/- Reading edition
Uses almost sure order under the joint measure and first moment bounds to identify
distributions of ordered filtrations and filtration sums.
-/

module

public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem ae_fst_le_snd {x y : Filtration2 L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂jointMeasure x y, p.1 ≤ p.2 := by
  have hq : ∀ q : ℚ, jointMeasure x y (Ici (q : ℝ) ×ˢ Iio (q : ℝ)) = 0 := fun q => by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), jointMeasure_Ici_prod_Iio_same, ValuedLattice.rel_eq_zero_of_le (h q)]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hq)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, mem_prod.2 ⟨h2.le, h1⟩⟩

theorem distribution_eq_of_step_le_of_moment_ge {x y : Filtration2 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.mean2 ≤ x.mean2) :
    x.extendedGroupLaw = y.extendedGroupLaw := by
  have hle : ∀ᵐ p ∂jointMeasure x y, 0 ≤ p.2 - p.1 := (ae_fst_le_snd h).mono fun p hp => sub_nonneg.2 hp
  have hi : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (jointMeasure x y) :=
    (integrable_snd x y).sub (integrable_fst x y)
  have h0 : ∫ p, (p.2 - p.1) ∂jointMeasure x y = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (integrable_snd x y) (integrable_fst x y), ← degree_eq_integral_fst, ← degree_eq_integral_snd]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0
  rw [← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y]
  exact Measure.map_congr (he.mono fun p hp => by simpa [sub_eq_zero, eq_comm] using hp)

theorem sum_step_le {x y z : Filtration2 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [box_step_eq_iSup_int, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem distribution_eq_map_add {x y z : Filtration2 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.mean2 ≤ x.mean2 + y.mean2) : z.extendedGroupLaw = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [← distribution_box]
  exact (distribution_eq_of_step_le_of_moment_ge (sum_step_le h) (by rwa [degree_box])).symm

end Filtration2
end AuxiliaryTheory
