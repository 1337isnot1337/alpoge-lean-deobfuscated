/- Reading edition
Shows that strict transform ideals and the exceptional ideal behave well under
isomorphisms and under restriction to closed subschemes forming a commuting square with
the blowup, including the updated boundary list.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem ker_le_of_factorization {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h
  exact Scheme.Hom.le_ker_comp e g

theorem strict_transform_comap_iso {X X₁ X₁' : Scheme.{u}} (π : X₁ ⟶ X)
    (f : X₁' ≅ X₁) (Z D : X.IdealSheafData) (hEffective4 : isEffectiveCartierIdeal (Z.comap π))
    [QuasiCompact (offCenterInclusion π Z D)]
    [QuasiCompact (offCenterInclusion (f.hom ≫ π) Z D)] :
    (strictTransformIdeal π Z D).comap f.hom = strictTransformIdeal (f.hom ≫ π) Z D := by
  have hStrictComap : strictTransformIdeal (f.hom ≫ π) Z D
      = strictTransformIdeal f.hom (Z.comap π) (D.comap π) :=
    strict_transform_congr (f.hom ≫ π) f.hom Z D (Z.comap π) (D.comap π)
      (by rw [Scheme.IdealSheafData.comap_comp])
      (by rw [Scheme.IdealSheafData.comap_comp])
  obtain ⟨m₀, hiso, hm₀⟩ :=
    Scheme.IdealSheafData.exists_subscheme_iso_of_iso f.hom (D.comap π)
  have := hiso
  have hsupp : ((Z.comap π).comap f.hom).support.compl
      = f.hom ⁻¹ᵁ (Z.comap π).support.compl := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : m₀ ⁻¹ᵁ totalTransformOffCenter π Z D
      = ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ (f.hom ⁻¹ᵁ (Z.comap π).support.compl) :=
    congrArg (fun w => w ⁻¹ᵁ (Z.comap π).support.compl) hm₀
  have hV' : totalTransformOffCenter f.hom (Z.comap π) (D.comap π)
      = m₀ ⁻¹ᵁ totalTransformOffCenter π Z D := by
    rw [h1]
    exact congrArg (fun W => ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ W) hsupp
  have hCompEq : m₀ ≫ ((D.comap π).subschemeι ≫ inv f.hom)
      = ((D.comap π).comap f.hom).subschemeι := by
    rw [← Category.assoc, hm₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hInvComp : inv m₀ ≫ ((D.comap π).comap f.hom).subschemeι
      = (D.comap π).subschemeι ≫ inv f.hom := by
    rw [IsIso.inv_comp_eq, hCompEq]
  have hCenterLe : totalTransformOffCenter π Z D
      ≤ inv m₀ ⁻¹ᵁ totalTransformOffCenter f.hom (Z.comap π) (D.comap π) := by
    rw [hV']
    have h3 : inv m₀ ⁻¹ᵁ (m₀ ⁻¹ᵁ totalTransformOffCenter π Z D)
        = (inv m₀ ≫ m₀) ⁻¹ᵁ totalTransformOffCenter π Z D := rfl
    rw [h3, IsIso.inv_hom_id]
    simp
  have hResLeEq : (Scheme.Hom.resLE m₀ (totalTransformOffCenter π Z D)
        (totalTransformOffCenter f.hom (Z.comap π) (D.comap π)) (le_of_eq hV'))
      ≫ (offCenterInclusion π Z D ≫ inv f.hom)
      = offCenterInclusion f.hom (Z.comap π) (D.comap π) := by
    rw [off_center_inclusion_def π Z D,
      off_center_inclusion_def f.hom (Z.comap π) (D.comap π),
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc, hCompEq]
  have hResLeInv : (Scheme.Hom.resLE (inv m₀)
        (totalTransformOffCenter f.hom (Z.comap π) (D.comap π))
        (totalTransformOffCenter π Z D) hCenterLe)
      ≫ offCenterInclusion f.hom (Z.comap π) (D.comap π)
      = offCenterInclusion π Z D ≫ inv f.hom := by
    rw [off_center_inclusion_def f.hom (Z.comap π) (D.comap π),
      off_center_inclusion_def π Z D, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Category.assoc, hInvComp, Category.assoc]
  have hcomp : (offCenterInclusion π Z D ≫ inv f.hom) ≫ f.hom
      = offCenterInclusion π Z D := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : QuasiCompact (offCenterInclusion π Z D ≫ inv f.hom) := inferInstance
  have : QuasiCompact ((offCenterInclusion π Z D ≫ inv f.hom) ≫ f.hom) := by
    rw [hcomp]
    infer_instance
  have hL := comap_ker_comp_open_immersion
    (offCenterInclusion π Z D ≫ inv f.hom) f.hom
  rw [hcomp] at hL
  rw [hStrictComap, strict_ideal_eq_off_center_ker π Z D, hL,
    strict_ideal_eq_off_center_ker f.hom (Z.comap π) (D.comap π)]
  exact le_antisymm (ker_le_of_factorization _ _ _ hResLeEq) (ker_le_of_factorization _ _ _ hResLeInv)

theorem exists_subscheme_isos_of_strict_transform {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (hKerEq15 : Scheme.Hom.ker ι₁ = strictTransformIdeal π Z (Scheme.Hom.ker ι)) :
    ∃ (e : S ≅ (Scheme.Hom.ker ι).subscheme)
      (e₁ : S₁ ≅ (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subscheme),
      e.hom ≫ (Scheme.Hom.ker ι).subschemeι = ι ∧
        e₁.hom ≫ (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ ∧
        e₁.hom ≫ strictTransformLift π Z (Scheme.Hom.ker ι) = ρ ≫ e.hom := by
  have hKerEq : (Scheme.Hom.ker ι).subschemeι.ker = Scheme.Hom.ker ι :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hStrictKer : (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subschemeι.ker
      = strictTransformIdeal π Z (Scheme.Hom.ker ι) :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hu : IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq hKerEq) ≫
      (Scheme.Hom.ker ι).subschemeι = ι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq hKerEq)) :=
    IsClosedImmersion.isIso_of_ker_eq ι (Scheme.Hom.ker ι).subschemeι _ hu hKerEq.symm
  have hu₁ : IsClosedImmersion.lift (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subschemeι ι₁
        (le_of_eq (hStrictKer.trans hKerEq15.symm)) ≫
      (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (hStrictKer.trans hKerEq15.symm))) :=
    IsClosedImmersion.isIso_of_ker_eq ι₁ (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subschemeι _
      hu₁ (hKerEq15.trans hStrictKer.symm)
  refine ⟨asIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq hKerEq)),
    asIso (IsClosedImmersion.lift (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (hStrictKer.trans hKerEq15.symm))), hu, hu₁, ?_⟩
  rw [← cancel_mono (Scheme.Hom.ker ι).subschemeι, Category.assoc,
    strictTransformLift_comm π Z (Scheme.Hom.ker ι), ← Category.assoc]
  simp only [asIso_hom]
  rw [hu₁, Category.assoc, hu, hsq]

theorem strict_transform_comap_closed_immersion {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (hKerEq15 : Scheme.Hom.ker ι₁ = strictTransformIdeal π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (Scheme.Hom.ker ι :: E))
    (hLeCenter : Scheme.Hom.ker ι ≤ Z) (hπ : isBlowup π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (strictTransformIdeal π Z D).comap ι₁ =
      strictTransformIdeal ρ (Z.comap ι) (D.comap ι) := by
  obtain ⟨e, e₁, he, he₁, hcomm⟩ :=
    exists_subscheme_isos_of_strict_transform π Z ι ι₁ ρ hsq hKerEq15
  have : IsLocallyNoetherian (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subscheme :=
    subscheme_locallyNoetherian _
  have hq := strictTransformLift_isBlowup π Z (Scheme.Hom.ker ι) hπ
  have hIsoComp : (e₁.hom ≫ strictTransformLift π Z (Scheme.Hom.ker ι)) ≫
      (Scheme.Hom.ker ι).subschemeι = ρ ≫ ι := by
    rw [Category.assoc, strictTransformLift_comm, ← Category.assoc, he₁, hsq]
  have hTransform := strictTransform_comap_eq p π Z (Scheme.Hom.ker ι) E hNormalCrossings2 hLeCenter hπ D hD
  have h1 : (strictTransformIdeal π Z D).comap ι₁
      = ((strictTransformIdeal π Z D).comap
          (strictTransformIdeal π Z (Scheme.Hom.ker ι)).subschemeι).comap e₁.hom := by
    rw [← he₁, Scheme.IdealSheafData.comap_comp]
  rw [h1, hTransform, strict_transform_comap_iso
    (strictTransformLift π Z (Scheme.Hom.ker ι)) e₁ (Z.comap (Scheme.Hom.ker ι).subschemeι)
    (D.comap (Scheme.Hom.ker ι).subschemeι) hq.1]
  refine strict_transform_congr _ ρ _ _ _ _ ?_ ?_
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hIsoComp]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hIsoComp]

theorem exceptional_ideal_comap_square {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S) (hsq : ι₁ ≫ π = ρ ≫ ι)
    (Z : X.IdealSheafData) :
    (exceptionalIdeal π Z).comap ι₁ = exceptionalIdeal ρ (Z.comap ι) := by
  rw [exceptional_ideal_eq_comap, exceptional_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem new_boundary_comap_closed_immersion {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (hKerEq15 : Scheme.Hom.ker ι₁ = strictTransformIdeal π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (Scheme.Hom.ker ι :: E))
    (hLeCenter : Scheme.Hom.ker ι ≤ Z) (hπ : isBlowup π Z) :
    (List.map (strictTransformIdeal π Z) E ++ [exceptionalIdeal π Z]).map
        (fun A => A.comap ι₁) =
      List.map (strictTransformIdeal ρ (Z.comap ι)) (List.map (fun D => D.comap ι) E) ++
        [exceptionalIdeal ρ (Z.comap ι)] := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left ?_
    intro D hD
    exact strict_transform_comap_closed_immersion p π Z ι ι₁ ρ hsq hKerEq15 E hNormalCrossings2 hLeCenter hπ D hD
  · rw [exceptional_ideal_comap_square π ι ι₁ ρ hsq Z]

end SchemeGeometry

end
