/- Reading edition
Expresses the meet of two filtrations through the pushforward of their joint coupling
measure under min, and relates first moments of translates, meets and differences under
cancellation by opposite pairs.
-/

module

public import P.Auxiliary.F.FiltrationPairingAndOpposites

import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

import P.Auxiliary.P.PositivePartIntegralsDetermineMeasures

@[expose] public section

open Filter Topology MeasureTheory Set

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.FieldInvariants

open MetricCone Filtration2

variable {L : Type*} [CompleteValuedLattice L] {n n' x y : Filtration2 L}

theorem law_inf_eq_map_min (x y : Filtration2 L) : (x ⊓ y).extendedGroupLaw = (jointMeasure x y).map fun p => min p.1 p.2 := by
  refine extendedGroupLaw_eq_of_tail _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], jointMeasure_Ici_prod_Ici]; rfl
theorem integral_posPart_sub_eq_moment_sub (x y : Filtration2 L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂jointMeasure x y = y.mean2 - (x.translate2 r ⊓ y).mean2 := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (jointMeasure x y) :=
    (memLp_snd_jointMeasure x y).integrable one_le_two
  rw [Filtration2.mean2, Filtration2.mean2, law_inf_eq_map_min, jointMeasure_translate_left, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← map_snd_jointMeasure x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((memLp_fst_jointMeasure x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem firstMoment_inf_box_eq_add (h : IsOpposite n n') (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).mean2 = (x ⊓ y).mean2 + n.mean2 := by
  have e1 := firstMoment_mono2 (le_inf (box_mono inf_le_left le_rfl) (box_mono inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := firstMoment_mono2 (le_inf
    (by simpa [h.box_opposite_cancel hx] using box_mono (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.box_opposite_cancel hy] using box_mono (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [degree_box] at e1 e2; linarith [h.mean2]
theorem cancelsOnSteps_translate (hx : CancelsOnSteps n n' x) (r : ℝ) : CancelsOnSteps n n' (x.translate2 r) :=
  fun a => hx (a - r)
theorem map_sub_jointMeasure_box_eq (h : IsOpposite n n') (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) :
    ((jointMeasure (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (jointMeasure x y).map fun q => q.1 - q.2 := by
  rw [jointMeasure_swap (y ⊞₂ n), jointMeasure_swap y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : Filtration2 L) : Integrable id ((jointMeasure u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((memLp_snd_jointMeasure u v).integrable one_le_two).sub ((memLp_fst_jointMeasure u v).integrable one_le_two))
  refine MeasureFacts.measure_eq_of_positivePart_integrals_eq (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_posPart_sub_eq_moment_sub, integral_posPart_sub_eq_moment_sub, ← box_translate_left, firstMoment_inf_box_eq_add h (cancelsOnSteps_translate hy r) hx,
    degree_box]; ring

end AuxiliaryTheory.PrimeCoordinates.FieldInvariants
