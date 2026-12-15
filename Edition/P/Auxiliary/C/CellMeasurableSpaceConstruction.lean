/- Reading edition
Builds a measurable space whose sets have cells in a given class, and shows functions with
suitable superlevel set cells are measurable and pull back measurable sets accordingly.
-/

module

public import P.Auxiliary.C.ClosedBoundedSublattices
public import P.Auxiliary.M.MeasureLatticeLevelSetFiltrations

@[expose] public section

open MeasureTheory
noncomputable section
namespace AuxiliaryTheory
variable {L : Type*} [CompleteValuedLattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem Filtration2.IsOpposite.isCellSplit_family {x x' : Filtration2 L} (h : Filtration2.IsOpposite x x') :
    IsClosedBoundedSublattice {S | Filtration2.IsCellSplit x x' S} := by
  obtain ⟨hb, ht, hs, hi, hc⟩ := h.compatible_elements_closed
  exact ⟨ht, hb, fun a ha b hb => hs ha hb, fun a ha b hb => hi ha hb, fun a ha => hc ha⟩

namespace IsClosedBoundedSublattice
variable (h : IsClosedBoundedSublattice 𝒟) (C : MeasureLattice Ω L)

@[reducible] def cellMeasurableSpace : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [C.cell_empty]; exact h.bot,
    by rw [Set.compl_empty, C.cellUniv]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := ⟨MeasurableSet.iUnion fun n => (hE n).1,
    by rw [C.cell_iUnion fun n => (hE n).1]; exact h.iSup_mem fun n => (hE n).2.1,
    by rw [Set.compl_iUnion, C.cell_iInter fun n => (hE n).1.compl]
       exact h.iInf_mem fun n => (hE n).2.2⟩

theorem measurable_of_cell_mem {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (down2 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.cellMeasurableSpace C] g := by
  refine @measurable_of_Ici ℝ Ω _ _ _ (h.cellMeasurableSpace C) _ _ _ g fun a => ?_
  have hlt : {ω | a ≤ g ω}ᶜ = ⋃ n : ℕ, {ω | -(a - 1 / (n + 1)) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, neg_le_neg_iff]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  change MeasurableSet {ω | a ≤ g ω} ∧ C.cell {ω | a ≤ g ω} ∈ 𝒟 ∧ C.cell {ω | a ≤ g ω}ᶜ ∈ 𝒟
  refine ⟨measurableSet_le measurable_const hg, up a, ?_⟩
  rw [hlt, C.cell_iUnion (E := fun n : ℕ => {ω | -(a - 1 / (n + 1)) ≤ -g ω})
    fun n => measurableSet_le measurable_const hg.neg]
  exact h.iSup_mem fun n => down2 _

include h in
theorem cell_preimage_mem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (down2 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟)
    {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have hm : Measurable[h.cellMeasurableSpace C] g :=
    (@measurable_pi_iff Ω J (fun _ => ℝ) (h.cellMeasurableSpace C) _ g).2 fun i =>
      h.measurable_of_cell_mem C (measurable_pi_iff.1 hg i) (up i) (down2 i)
  obtain ⟨-, hc, -⟩ := hm hF
  exact hc
end IsClosedBoundedSublattice

end AuxiliaryTheory
