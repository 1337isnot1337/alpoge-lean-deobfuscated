/- Reading edition
Proves the stalk map into the function field is injective using affineness and
scheme-theoretic dominance of the generic fiber inclusion.
-/

module
public import P.AbelianHeights.G.GenericFiberMapProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth

open CategoryTheory AlgebraicGeometry

public theorem stalk_map_injective : StalkMapInjective := by
  intro L R _ _ _ _ _ A 𝒩 z h
  haveI := genericMap_isAffineHom 𝒩
  haveI := generic_is_scheme_theoretically_dominant 𝒩 (IsFractionRing.injective R L)
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
  haveI : Nonempty (𝒩.generic2 ⁻¹ᵁ U) := ⟨⟨_, h.mem_open U.isOpen hz⟩⟩
  rw [stalkToFunctionField_germ] at ht
  have h1 : 𝒩.generic2.app U s = 0 := by
    apply A.toOver.left.germToFunctionField_injective (𝒩.generic2 ⁻¹ᵁ U)
    rw [map_zero]
    exact ht
  rw [Scheme.Hom.app_injective 𝒩.generic2 U (h1.trans (map_zero _).symm), map_zero]

end ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth
