/- Reading edition
Builds idempotent endomorphisms attached to measurable sets whose images are the
corresponding cells, shows they are multiplicative on intersections and additive on
disjoint unions, and characterizes split subspaces as those stable under them.
-/

module

public import P.Auxiliary.E.EndomorphismImagesAndDimension
public import P.Auxiliary.M.MeasureLatticeLevelSetFiltrations

@[expose] public section

open MeasureTheory
noncomputable section
namespace AuxiliaryTheory.EndomorphismTheory
universe u
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel

variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {Ω : Type*} [MeasurableSpace Ω]
  (C : MeasureLattice Ω (M.Sub Unit))

theorem exists_cell_projections2 : ∃ e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  exact ⟨fun E => if hE : MeasurableSet E then
    (exists_projector_of_isCompl (C.cell_isCompl hE)).choose else 0,
    fun E hE => by simpa [hE] using (exists_projector_of_isCompl (C.cell_isCompl hE)).choose_spec⟩

theorem endo_ext_on_common_cells {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    {f g : M.toSubmoduleModel.endomorphismAlgebra}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have hK : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      C.cell G ≤ Sub.comapEnd (f - g) ⊥ := fun G hG h₁ h₂ => Sub.le_iff_pointwise.2 fun x hx => by
    simpa [Sub.mem_comapEnd, funext_iff, sub_eq_zero] using fun _ => h G hG h₁ h₂ x hx
  have hs : ∀ A, MeasurableSet A → (A ⊆ E ∨ A ⊆ Eᶜ) → C.cell A ≤ Sub.comapEnd (f - g) ⊥ := by
    intro A hA hSplit
    have h' : ∀ B ⊆ A, B ⊆ E ∨ B ⊆ Eᶜ := fun B hB => hSplit.imp hB.trans hB.trans
    rw [← Set.inter_union_compl A F, C.cellUnion _ _ (hA.inter hF) (hA.inter hF.compl)]
    exact sup_le (hK _ (hA.inter hF) (h' _ Set.inter_subset_left) (.inl Set.inter_subset_right))
      (hK _ (hA.inter hF.compl) (h' _ Set.inter_subset_left) (.inr Set.inter_subset_right))
  have htop : (⊤ : M.Sub Unit) ≤ Sub.comapEnd (f - g) ⊥ := by
    rw [← (C.cell_isCompl hE).sup_eq_top]
    exact sup_le (hs E hE (Or.inl le_rfl)) (hs _ hE.compl (Or.inr le_rfl))
  exact sub_eq_zero.1 (endoMap_top_eq_bot_iff.1 (le_bot_iff.1 ((Sub.gc_mapEnd_comapEnd _).le_iff_le.2 htop)))

section MeasurableSets
variable {C} {e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem cell_projection_fixes_subset (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ E) : (e E).1 (x ()) = x () := by
  exact idempotent_fixes_image_coord (he E hE).1
    ((he E hE).2.1 ▸ Sub.le_iff_pointwise.1 (C.cell_mono_ae hG hE h.eventuallyLE) hx) ()

theorem cell_projection_zero_on_complement (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ Eᶜ) : (e E).1 (x ()) = 0 := by
  exact mul_zero_annihilates_image_coord (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2 ▸ Sub.le_iff_pointwise.1 (C.cell_mono_ae hG hE.compl h.eventuallyLE) hx) ()

theorem cell_projection_univ : e Set.univ = 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := he Set.univ MeasurableSet.univ
  refine projector_eq_of_ranges_eq h₀ (one_mul 1) ?_ ?_
  · rw [h₁, C.cellUniv, Sub.mapEnd_one]
  · rw [h₂, Set.compl_univ, C.cell_empty, sub_self, Sub.mapEnd_zero]

theorem cell_projection_inter (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  have hEF := hE.inter hF
  refine endo_ext_on_common_cells C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  rcases h₂ with h₂ | h₂
  · rw [cell_projection_fixes_subset he hF hG hx h₂]
    rcases h₁ with h₁ | h₁
    · rw [cell_projection_fixes_subset he hEF hG hx (Set.subset_inter h₁ h₂), cell_projection_fixes_subset he hE hG hx h₁]
    · rw [cell_projection_zero_on_complement he hEF hG hx (h₁.trans (Set.compl_subset_compl.2 Set.inter_subset_left)),
        cell_projection_zero_on_complement he hE hG hx h₁]
  · rw [cell_projection_zero_on_complement he hF hG hx h₂, map_zero,
      cell_projection_zero_on_complement he hEF hG hx (h₂.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem cell_projection_union_of_disjoint (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    e (E ∪ F) = e E + e F := by
  have hEF := hE.union hF
  refine endo_ext_on_common_cells C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  rcases h₁ with h₁ | h₁
  · rw [cell_projection_fixes_subset he hEF hG hx (h₁.trans Set.subset_union_left), cell_projection_fixes_subset he hE hG hx h₁,
      cell_projection_zero_on_complement he hF hG hx (h₁.trans (Set.subset_compl_iff_disjoint_right.2 h)), add_zero]
  · rw [cell_projection_zero_on_complement he hE hG hx h₁, zero_add]
    rcases h₂ with h₂ | h₂
    · rw [cell_projection_fixes_subset he hEF hG hx (h₂.trans Set.subset_union_right), cell_projection_fixes_subset he hF hG hx h₂]
    · rw [cell_projection_zero_on_complement he hF hG hx h₂, cell_projection_zero_on_complement he hEF hG hx
        (Set.compl_union E F ▸ Set.subset_inter h₁ h₂)]

theorem cell_split_iff_projection_invariant (S : M.Sub Unit) :
    C.IsCellSplit S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (e E) S ≤ S := by
  exact forall₂_congr fun E hE => by rw [mapEnd_le_iff_split (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end MeasurableSets

end AuxiliaryTheory.EndomorphismTheory
