/- Reading edition
Proves that every stalk map of a smooth morphism of schemes is formally smooth, by passing
to affine opens around the point and its image.
-/

import P.SurfaceInequalities.S.SmoothLocusOfIntegralChart
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.generic_reduction_proof
open CategoryTheory AlgebraicGeometry

theorem stalkMap_formallySmooth_of_smooth {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (x : X) :
    (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  have hxf : x ∈ f ⁻¹ᵁ V := hxV
  obtain ⟨W, hW, hxW, hWSub⟩ := exists_isAffineOpen_mem_and_subset hxf
  have hWV : W ≤ f ⁻¹ᵁ V := hWSub
  let xW : W := ⟨x, hxW⟩
  let fxV : V := ⟨f x, hxV⟩
  let R := Γ(Y, V)
  let B := Γ(X, W)
  let S := X.presheaf.stalk (xW : X)
  let stalkRing := Y.presheaf.stalk (fxV : Y)
  letI : Algebra R B := (f.appLE V W hWV).hom.toAlgebra
  letI : Algebra B S := (X.presheaf.germ W x hxW).hom.toAlgebra
  letI : Algebra R stalkRing := (Y.presheaf.germ V (f x) hxV).hom.toAlgebra
  have : IsLocalization.AtPrime S (hW.primeIdealOf xW).asIdeal := hW.isLocalization_stalk xW
  have : IsLocalization.AtPrime stalkRing (hV.primeIdealOf fxV).asIdeal := hV.isLocalization_stalk fxV
  letI : Algebra stalkRing S := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R stalkRing S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (X.presheaf.germ W x hxW).hom ((f.appLE V W hWV).hom r) =
      (f.stalkMap x).hom ((Y.presheaf.germ V (f x) hxV).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  have : Algebra.FormallySmooth R B := (Smooth.smooth_appLE f hV hW hWV).formallySmooth
  have : Algebra.FormallySmooth B S := Algebra.FormallySmooth.of_isLocalization (hW.primeIdealOf xW).asIdeal.primeCompl
  have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R B S
  exact Algebra.FormallySmooth.localization_base (hV.primeIdealOf fxV).asIdeal.primeCompl

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.generic_reduction_proof
