/- Reading edition
Expresses meet laws and first moments through joint measures and proves that adding a
common cancelling filtration preserves the distribution of coordinate differences.
-/

module

public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.P.PositivePartMomentsDetermineMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationGeometry2
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L] {n n' x y : Filtration2 L}

theorem law_inf_eq_map_min (x y : Filtration2 L) : (x ⊓ y).marginalMeasure = (jointMeasure x y).map fun p => min p.1 p.2 :=
  filtrationLaw_eq_of_tail _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, step_inf, ← jointMeasure_Ici_prod_Ici]
    congr 1
    ext p
    simp [Prod.le_def]

theorem integral_posPart_sub_eq_moment_sub (x y : Filtration2 L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂jointMeasure x y = y.firstMoment - (x.translate2 r ⊓ y).firstMoment := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (jointMeasure x y) :=
    ((integrable_fst x y).add (integrable_const r)).inf (integrable_snd x y)
  rw [firstMoment_eq_integral_snd x y, firstMoment, law_inf_eq_map_min, integral_map (by fun_prop) (by fun_prop), jointMeasure_translate_left,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (integrable_snd x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem firstMoment_inf_box_eq_add (h : IsOpposite n n') (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).firstMoment = (x ⊓ y).firstMoment + n.firstMoment := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((box_mono inf_le_left le_rfl).trans_eq (h.box_opposite_cancel hx))
        ((box_mono inf_le_right le_rfl).trans_eq (h.box_opposite_cancel hy))
    have := firstMoment_mono2 le
    rw [firstMoment_box, h.firstMoment] at this
    linarith
  · rw [← firstMoment_box]
    exact firstMoment_mono2 (le_inf (box_mono inf_le_left le_rfl) (box_mono inf_le_right le_rfl))

theorem cancelsOnSteps_translate (hx : CancelsOnSteps n n' x) (r : ℝ) : CancelsOnSteps n n' (x.translate2 r) := fun a => hx (a - r)

theorem map_sub_jointMeasure_box_eq (h : IsOpposite n n') (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) :
    ((jointMeasure (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (jointMeasure x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : Filtration2 L, Integrable (fun t => t) ((jointMeasure u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_fst u v).sub (integrable_snd u v))
  have cut : ∀ (u v : Filtration2 L) (r : ℝ), ∫ t, max (t - r) 0 ∂((jointMeasure u v).map fun q => q.1 - q.2) =
      u.firstMoment - (v.translate2 r ⊓ u).firstMoment := fun u v r => by
    rw [← integral_posPart_sub_eq_moment_sub, jointMeasure_swap v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine PositivePartMoments.measure_eq_of_positivePart_integrals_eq (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← box_translate_left, firstMoment_inf_box_eq_add h (cancelsOnSteps_translate hy r) hx, firstMoment_box]
  ring

end AuxiliaryTheory.PrimeCoordinates.FiltrationGeometry2
