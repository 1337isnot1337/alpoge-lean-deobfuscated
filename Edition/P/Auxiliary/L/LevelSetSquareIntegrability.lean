/- Reading edition
Shows that a measurable real function whose superlevel cells agree with a filtration's
steps lies in L², and gives an L² representative whose principal projections recover the
filtrations of both g and −g.
-/

module

public import P.Auxiliary.M.MeasureLatticeLevelSetFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MeasureFiltrations
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L]

theorem memLp_two_of_cell_eq_step (C : MeasureLattice Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : Filtration2 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have e : C.ν.map g = x.extendedGroupLaw := by
    refine (Measure.ext_of_Ici _ _ fun a => ?_)
    rw [Measure.map_apply hg measurableSet_Ici]
    have h1 := C.valCell {ω | a ≤ g ω} (measurableSet_le measurable_const hg)
    rw [h a, ← Filtration2.distribution_Ici] at h1
    have h2 : g ⁻¹' Set.Ici a = {ω | a ≤ g ω} := rfl
    rw [h2]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1.symm
  have hm := Filtration2.memLp_two_id2 x
  rw [← e] at hm
  exact (memLp_map_measure_iff (g := fun a : ℝ => a) aestronglyMeasurable_id hg.aemeasurable).1 hm

theorem exists_lp_of_opposite_level_sets (C : MeasureLattice Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : Filtration2 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.level2 f = x ∧ C.level2 (-f) = x' := by
  have hL := memLp_two_of_cell_eq_step C hg fun a => (h a).1
  refine ⟨hL.toLp g, hL.coeFn_toLp, ?_, ?_⟩
  · exact Filtration2.ext (funext fun a => (C.step_level_relation _ hg hL.coeFn_toLp a).trans (h a).1)
  · have hn : (-hL.toLp g : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -g ω :=
      (Lp.coeFn_neg _).trans (hL.coeFn_toLp.mono fun ω hω => by simp [hω])
    exact Filtration2.ext (funext fun a => (C.step_level_relation _ hg.neg hn a).trans (h a).2)

end AuxiliaryTheory.MeasureFiltrations
