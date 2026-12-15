/- Reading edition
Transports the auxiliary center condition to open neighborhoods along a surjective locally
open immersion and derives global descent assuming locality.
-/

import Mathlib
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.O.OpenRestrictionOfCenterCertificates
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.M.MarkedAdmissibilityDescentOnOpenCovers
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

variable {A B C : Scheme.{u}}

theorem comap_openImageIso_inv (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (J : B.IdealSheafData) :
    ((J.comap γ).comap W.ι).comap (openImageIso γ W h).inv = J.comap (openImage γ W h).ι := by
  simp [← open_image_iso_inv_comp_restriction γ W h]

theorem preimage_openImageIso_inv (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (S : Set ↥B) :
    (openImageIso γ W h).inv.base ⁻¹' (W.ι.base ⁻¹' (γ.base ⁻¹' S))
      = (openImage γ W h).ι.base ⁻¹' S := by
  ext x
  simp [← open_image_iso_inv_comp_restriction γ W h]

theorem openImage_inclusion_comp (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (openImage γ W h).ι ≫ f = (openImageIso γ W h).inv ≫ W.ι ≫ γ ≫ f :=
  (open_image_iso_inv_comp_assoc γ W h f).symm

theorem auxiliary_center_on_neighborhood
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionCompatibility k)
    {k : Type u} [Field k] {W W' : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : CoordinateCoverStage.IsLocallyOpenImmersion g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (hStageHyp2 : AuxiliaryCenterCondition W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g))
    (x : ↥W) :
    ∃ V : W.Opens, x ∈ V ∧
      AuxiliaryCenterCondition V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι) := by
  obtain ⟨U, hU, hxU⟩ := exists_open_image_mem_of_surjective g hg x
  refine ⟨openImage g U hU, hxU, ?_⟩
  have hres := hStageHyp2.restrict2 (hopen k) U
  have hLocalRes := AuxiliaryCenterCondition.comap_iso_of_structure_map_eq2 (openImageIso g U hU).symm
    (openImage_inclusion_comp g U hU p) hres
  simp only [Iso.symm_hom, comap_openImageIso_inv, preimage_openImageIso_inv] at hLocalRes
  exact hLocalRes

def AuxiliaryCenterConditionIsLocal : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
    (∀ x : ↥W, ∃ V : W.Opens, x ∈ V ∧
      AuxiliaryCenterCondition V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι)) →
    AuxiliaryCenterCondition W p N μ Mem Z

theorem auxiliary_center_descends_open_cover
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionCompatibility k)
    (hGlue : AuxiliaryCenterConditionIsLocal.{u})
    (k : Type u) [Field k] (W W' : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : CoordinateCoverStage.IsLocallyOpenImmersion g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (hStageHyp2 : AuxiliaryCenterCondition W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g)) :
    AuxiliaryCenterCondition W p N μ Mem Z :=
  hGlue k W p N μ Mem Z
    (fun x => auxiliary_center_on_neighborhood hopen p g hg N μ Mem Z hStageHyp2 x)

end SchemeGeometry
