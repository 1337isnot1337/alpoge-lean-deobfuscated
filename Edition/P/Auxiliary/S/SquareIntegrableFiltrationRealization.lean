/- Reading edition
Proves square integrability from a measurable function’s filtration of upper level sets
and realizes paired filtrations by an L² function and its negative.
-/

module

public import P.Auxiliary.M.MeasureSpaceLatticeRepresentations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MeasureFiltrations
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L]

theorem memLp_two_of_cell_eq_step (C : MeasureLattice Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : Filtration2 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.extendedGroupLaw = C.ν.map g := Filtration2.compatible_group_law_unique x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.valCell _ (hg measurableSet_Ici)).symm
  exact (law ▸ Filtration2.memLp_two_weighted_sum x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem exists_lp_of_opposite_level_sets (C : MeasureLattice Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : Filtration2 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.level2 f = x ∧ C.level2 (-f) = x' := by
  have mem := memLp_two_of_cell_eq_step C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, Filtration2.ext (funext fun a => ?_), Filtration2.ext (funext fun a => ?_)⟩
  · exact (C.filtration_step _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.filtration_step _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end AuxiliaryTheory.MeasureFiltrations
