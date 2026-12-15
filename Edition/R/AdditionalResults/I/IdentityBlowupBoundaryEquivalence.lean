/- Reading edition
Shows that equal selected boundary ideals give equal identity blowup transforms and that
equivalence of the remaining boundary lists survives transformation and truncation.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryIndexShiftViaIdentityPullback
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.B.BasicMorphismAxiomVerifications
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

private theorem filter_map_eq_of_filter_eq {α : Type*} (p : α → Bool) (g : α → α)
    (hpg : ∀ a, p a = false → p (g a) = false) {A B : List α}
    (hAB : List.filter p A = List.filter p B) :
    List.filter p (A.map g) = List.filter p (B.map g) := by
  have key : ∀ L : List α,
      List.filter p (L.map g) = List.filter p ((List.filter p L).map g) := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : p a = true
      · simp [List.filter_cons, ha, ih]
      · have ha' : p a = false := by simpa using ha
        have hga : p (g a) = false := hpg a ha'
        simp [ha', hga, ih]
  rw [key A, key B, hAB]

private theorem boundary_equiv_map_of_top {X : Scheme.{u}} (g : X.IdealSheafData → X.IdealSheafData)
    (hg : g ⊤ = ⊤) {A B : List X.IdealSheafData} (h : ResolutionProblem.BoundaryEquiv A B) :
    ResolutionProblem.BoundaryEquiv (A.map g) (B.map g) := by
  rw [ResolutionProblem.boundary_equiv_iff] at h ⊢
  unfold ResolutionProblem.removeUnitIdeals at h ⊢
  refine filter_map_eq_of_filter_eq _ g ?_ h
  intro a ha
  have ha' : a = ⊤ := by simpa using ha
  subst ha'
  simp [hg]

private theorem boundary_equiv_erase_strict_prefix {X : Scheme.{u}} (Z : X.IdealSheafData)
    (A B : List X.IdealSheafData) (a b : ℕ) (ha : a < A.length) (hb : b < B.length)
    (h : ResolutionProblem.BoundaryEquiv (A.eraseIdx a) (B.eraseIdx b)) :
    ResolutionProblem.BoundaryEquiv
      (List.take (A.length - 1)
        ((List.map (strictTransformIdeal (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) A)
          ++ [exceptionalIdeal (𝟙 X) Z]).eraseIdx a))
      (List.take (B.length - 1)
        ((List.map (strictTransformIdeal (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
          ++ [exceptionalIdeal (𝟙 X) Z]).eraseIdx b)) := by
  have hcomap : ∀ I : X.IdealSheafData, I.comap (𝟙 X) = I := by
    intro I
    simp
  have hgtop : (fun D : X.IdealSheafData => strictTransformIdeal (𝟙 X) Z (D.comap (𝟙 X))) ⊤
      = (⊤ : X.IdealSheafData) := by
    show strictTransformIdeal (𝟙 X) Z ((⊤ : X.IdealSheafData).comap (𝟙 X)) = ⊤
    rw [hcomap]
    have h1 := comap_le_strict_transform_ideal (𝟙 X) Z (⊤ : X.IdealSheafData)
    rw [hcomap] at h1
    exact le_antisymm le_top h1
  have key : ∀ (C : List X.IdealSheafData) (c : ℕ), c < C.length →
      List.take (C.length - 1)
        ((List.map (strictTransformIdeal (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) C)
          ++ [exceptionalIdeal (𝟙 X) Z]).eraseIdx c)
        = List.map (fun D : X.IdealSheafData => strictTransformIdeal (𝟙 X) Z (D.comap (𝟙 X)))
            (C.eraseIdx c) := by
    intro C c hc
    have hlen : (List.map (fun D : X.IdealSheafData =>
        strictTransformIdeal (𝟙 X) Z (D.comap (𝟙 X))) (C.eraseIdx c)).length = C.length - 1 := by
      rw [List.length_map]
      exact List.length_eraseIdx_of_lt hc
    have hLengthGt : ∀ f : X.IdealSheafData → X.IdealSheafData, c < (C.map f).length := by
      intro f
      rw [List.length_map]
      exact hc
    simp only [List.map_map, Function.comp_def]
    rw [List.eraseIdx_append_of_lt_length (hLengthGt _)]
    rw [List.eraseIdx_map, ← hlen, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  rw [key A a ha, key B b hb]
  exact boundary_equiv_map_of_top (fun D : X.IdealSheafData => strictTransformIdeal (𝟙 X) Z (D.comap (𝟙 X)))
    hgtop h

theorem identity_transform_eq_of_get_eq (T : ResolutionProblem.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    identityBlowupTransformIdeal (T.withBoundary L₂) j₂ hj₂ = identityBlowupTransformIdeal (T.withBoundary L₁) j₁ hj₁ := by
  unfold identityBlowupTransformIdeal
  rw [boundary_component_eq_of_get_eq T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  rfl

theorem identity_boundary_equiv_of_erase (T : ResolutionProblem.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁)) :
    ResolutionProblem.BoundaryEquiv
      (List.take (L₂.length - 1) ((identityBlowupBoundary (T.withBoundary L₂) j₂ hj₂).eraseIdx j₂))
      (List.take (L₁.length - 1) ((identityBlowupBoundary (T.withBoundary L₁) j₁ hj₁).eraseIdx j₁)) := by
  unfold identityBlowupBoundary
  rw [boundary_component_eq_of_get_eq T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  exact boundary_equiv_erase_strict_prefix
    (boundaryComponentIdeal (T.withBoundary L₂) j₂ hj₂) L₂ L₁ j₂ j₁ hj₂ hj₁ hBoundaryEquiv

theorem identity_blowup_compatibility : IdentityBoundaryComparisonHypotheses.{u} :=
  ⟨smooth_id, surjective_id2, identity_transform_eq_of_get_eq, identity_boundary_equiv_of_erase⟩

end BoundaryStepCompatibility

end SchemeGeometry

end
