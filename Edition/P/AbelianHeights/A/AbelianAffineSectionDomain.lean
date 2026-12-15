/- Reading edition
Shows that for an affine open of an abelian variety over a field, base change of its
sections to ℂ along an embedding is an integral domain.
-/

module
public import P.AbelianHeights.C.ComplexAffineChartDimensionCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry Limits TensorProduct

private lemma fromSpec_comp_structure_eq {F : Type} [Field F] (A : AbelianVariety2 F)
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom
      (@algebraMap F Γ(A.toOver.left, W) _ _ (A.sectionAlgebra W))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.toOver.hom (isAffineOpen_top _) hW le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem complex_affine_sections_domain : complexAffineSectionsDomain := by
  intro F _ A σ W hW hWProp
  let := σ.toAlgebra
  let := A.sectionAlgebra W
  have hint : IsIntegral (pullback A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := A.toOver.hom))
      ℂ _
  let e : Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ)) ≅
      pullback hWProp.fromSpec (pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    (pullbackSpecIso F Γ(A.toOver.left, W) ℂ).symm ≪≫
      pullback.congrHom (fromSpec_comp_structure_eq A hWProp).symm rfl ≪≫
      (pullbackRightPullbackFstIso _ _ _).symm
  have : IsIntegral (Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ))) :=
    isIntegral_of_isOpenImmersion (e.hom ≫ pullback.snd _ _)
  have hd : IsDomain (Γ(A.toOver.left, W) ⊗[F] ℂ) := (affine_isIntegral_iff _).mp this
  exact (Algebra.TensorProduct.comm F ℂ Γ(A.toOver.left, W)).toMulEquiv.isDomain _

end ArithmeticCore.AbelianHeights2
