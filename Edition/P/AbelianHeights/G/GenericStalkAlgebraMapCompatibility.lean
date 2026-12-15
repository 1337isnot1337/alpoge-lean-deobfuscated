/- Reading edition
Shows that for a model over a base ring, composing the stalk map at the generic point with
a specialization map sends each base element to its image under the algebra maps.
-/

module
public import P.AbelianHeights.N.NeronModelStalkMaps

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth

open CategoryTheory AlgebraicGeometry

public theorem generic_stalk_map_algebraMap_compat : StalkMapCompatible := by
  intro L R _ _ _ A 𝒩 z h r
  have key : 𝒩.left.presheaf.germ ⊤ (genericPointImage 𝒩) trivial ≫ 𝒩.generic2.stalkMap (genericPoint _) =
      𝒩.generic2.appTop ≫ A.toOver.left.germToFunctionField ⊤ :=
    Scheme.Hom.germ_stalkMap _ _ _ _
  have e : baseToStalk3 𝒩 z ≫ stalkToFunctionField 𝒩 h = CommRingCat.ofHom (algebraMap R L) ≫
      (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, ← 𝒩.isPullback.w,
      Scheme.Hom.comp_appTop_assoc, baseToStalk3, stalkToFunctionField, Category.assoc, Category.assoc]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [key]
  exact congrArg (fun f => f.hom r) e

end ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth
