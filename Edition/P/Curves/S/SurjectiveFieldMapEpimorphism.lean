/- Reading edition
Shows that a surjective map of fields gives an epimorphism of spectra using flatness, then
transfers point properties along the resulting ring isomorphism.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry WeightedCopyFamily NodalFamily2

theorem surjective_field_map_epi : PointDescentInput := by
  intro _ L Ω _ _ ψ
  refine ⟨Flat.epi_of_flat_of_surjective _, fun X _ q h => ?_⟩
  let e := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun _ _ h => ψ.injective (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let φ := (Scheme.stalkClosedPointTo q).hom.codRestrict ψ.range fun a => h ⟨_, a, rfl, rfl⟩
  refine ⟨Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp φ)) ≫ X.fromSpecStalk _, ?_⟩
  refine .trans ?_ (Scheme.Spec_stalkClosedPointTo_fromSpecStalk q)
  rw [← Spec.map_comp_assoc]
  congr 2
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply (φ a))

end ArithmeticCore.SmoothCurveData.MainAssembly
