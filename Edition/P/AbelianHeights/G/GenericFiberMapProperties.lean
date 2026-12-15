/- Reading edition
Shows the stalk-to-function-field map agrees with germs, the generic fiber inclusion is
affine by base change, and it is scheme-theoretically dominant over a domain.
-/

module
public import P.AbelianHeights.N.NeronModelStalkMaps

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety2 L} (𝒩 : ImportedSmoothModel A R)

theorem stalkToFunctionField_germ {z : 𝒩.left} (h : genericPointImage 𝒩 ⤳ z) (U : 𝒩.left.Opens) (hz : z ∈ U)
    (s : Γ(𝒩.left, U)) :
    (stalkToFunctionField 𝒩 h).hom (𝒩.left.presheaf.germ U z hz s) =
      A.toOver.left.presheaf.germ (𝒩.generic2 ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz)
        (𝒩.generic2.app U s) := by
  have e : 𝒩.left.presheaf.germ U z hz ≫ stalkToFunctionField 𝒩 h = 𝒩.generic2.app U ≫
      A.toOver.left.presheaf.germ (𝒩.generic2 ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz) := by
    rw [stalkToFunctionField]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    exact Scheme.Hom.germ_stalkMap _ _ _ _
  exact congrArg (fun f => f.hom s) e

theorem genericMap_isAffineHom : IsAffineHom 𝒩.generic2 :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) 𝒩.isPullback.flip
    inferInstance

theorem generic_is_scheme_theoretically_dominant [IsDomain R] (hInjective38 : Function.Injective (algebraMap R L)) :
    IsSchemeTheoreticallyDominant 𝒩.generic2 := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
    rw [isDominant_iff]
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun p => ?_)
    have hb : Spec.map (CommRingCat.ofHom (algebraMap R L)) (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum R) :=
      PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ hInjective38)
    have hmem : (⊥ : PrimeSpectrum R) ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
      ⟨_, hb⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le))
  haveI : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    .of_isDominant _
  exact .of_isPullback 𝒩.isPullback.flip

end ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth
