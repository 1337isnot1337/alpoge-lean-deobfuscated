/- Reading edition
Combines tensor span, descent vanishing and related hypotheses by lifting the algebraic
closure of ℚ into the base field to prove the final descent statement.
-/

import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline
import P.AdditionalResults.T.TowerTransitivityReduction
import P.AdditionalResults.F.FieldOfDefinitionDescent

set_option autoImplicit false
namespace UniformBounds2.AnalyticRelationPropagationProof
open IntermediateField GT Set GeneralTypeDescentAndProducts
open Coordinates4 (Qbar)

theorem main_of_descent_hypotheses : UniformBounds2.SubfieldDescentAlgClosedStep := by
  intro _ down r k F L _ _ _ _ _ _ _ _ K _ _ j _ f fr W gt
  let _ : Algebra Qbar k := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := k)).toRingHom.toAlgebra
  obtain ⟨s, G, fs, hfs, -, hAdjoinTop, hOutputSpec⟩ := TowerTransitivityReduction.exists_finite_descent_trdeg_eq f finite_empty
  obtain ⟨s', g, hsFinite, fg, -, tg, dg⟩ := TowerTransitivityReduction.exists_finite_descent_trdeg_eq gt.1 finite_empty
  have hAdjoinImageTop : adjoin F (j '' G) = ⊤ := by rw [← adjoin_image_adjoin_eq, hAdjoinTop, coe_top, image_univ, fr.1]
  choose t hFinite43 ht using fun w : W => exists_finite_generators3 (hAdjoinImageTop.ge (mem_top (x := w.1)))
  obtain ⟨S, hSFinite, a, b⟩ : ∃ S : Set F, S.Finite ∧ s' ⊆ S ∧ ∀ w ∈ g, t w ⊆ S :=
    ⟨s' ∪ ⋃ w ∈ g, t w, hsFinite.union (fg.biUnion fun w _ => hFinite43 w), subset_union_left, fun w m => (subset_biUnion_of_mem (u := t) m).trans subset_union_right⟩
  obtain ⟨M, k₀, hM, f₀, h₀⟩ := exists_finiteType_subfield (k := k) Qbar (((fs.image (algebraMap k L)).union (hSFinite.image (algebraMap F L))).union (hfs.image j))
  have := charZero_of_algebra Qbar k₀
  obtain ⟨j', hj⟩ : ∃ j' : adjoin k₀ G →ₐ[k₀] L, ∀ a, j' a = j a := ⟨(j.restrictScalars k₀).comp (adjoin k₀ G).val, fun _ => rfl⟩
  have hImageSubRange : j '' G ⊆ range j' := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨⟨x, subset_adjoin _ _ m⟩, hj _⟩
  have fr' : GridBoundary F j' := ⟨top_unique (hAdjoinImageTop.ge.trans (adjoin.mono _ _ _ hImageSubRange)), fr.2.trans (hOutputSpec k₀ fun x m => ⟨⟨x, (h₀ x).2 (hM (.inl (.inl ⟨x, m, rfl⟩)))⟩, rfl⟩)⟩
  have hFinAdjoinS : FinitenessOverClosure k₀ (adjoin k₀ S) := companion_of_image_in_descended_field (IsScalarTower.toAlgHom k F L) h₀ fun x m => hM (.inl (.inr ⟨x, m, rfl⟩))
  have hFinAdjoinG : FinitenessOverClosure k₀ (adjoin k₀ G) := companion_of_image_in_descended_field j h₀ fun x m => hM (.inr ⟨x, m, rfl⟩)
  obtain ⟨C, hC⟩ := exists_descended_field down j' (TowerTransitivityReduction.fg_top_adjoin_finite hfs) fr' (adjoin k₀ S) W gt fg tg (dg _ fun x m => ⟨⟨x, subset_adjoin _ _ (a m)⟩, rfl⟩)
    (fun w m => ht w (adjoin (adjoin k₀ S) (range j')).toSubfield
      (fun c n => IntermediateField.algebraMap_mem (adjoin (adjoin k₀ S) (range j')) (⟨c, subset_adjoin _ _ (b w m n)⟩ : adjoin k₀ S)) (hImageSubRange.trans (subset_adjoin _ _)))
    fun L₀ j₀ h => r k₀ (adjoin k₀ S) L₀ (adjoin k₀ G) j₀ f₀ (TowerTransitivityReduction.fg_top_adjoin_finite hSFinite) hFinAdjoinS (TowerTransitivityReduction.fg_top_adjoin_finite hfs) hFinAdjoinG h
  refine ⟨adjoin k (Subtype.val '' (C : Set (adjoin k₀ G))), ?_⟩
  rw [adjoin_image_adjoin_eq, image_image, hC]
  exact congrArg _ (image_congr fun x _ => hj x)
end UniformBounds2.AnalyticRelationPropagationProof
