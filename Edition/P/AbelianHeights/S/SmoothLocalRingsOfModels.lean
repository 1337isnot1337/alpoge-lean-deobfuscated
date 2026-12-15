/- Reading edition
Shows the generic point specializes to every point of a smooth model, identifies local
rings with stalk images, and concludes every local ring is a smooth local algebra.
-/

module
public import P.AbelianHeights.G.GenericStalkAlgebraMapCompatibility
public import P.AbelianHeights.R.RegularFractionsOnAffineCharts
public import P.AbelianHeights.S.StalkMapInjectivityProof
public import P.AbelianHeights.S.StalkFormalSmoothnessProof

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2

namespace localRingsAreSmooth

open CategoryTheory AlgebraicGeometry Limits NumberField

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety2 L} (𝒩 : ImportedSmoothModel A R)

theorem genericPoint_specializes2 [IsDomain R] (hInjective38 : Function.Injective (algebraMap R L)) (z : 𝒩.left) :
    genericPointImage 𝒩 ⤳ z := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  have hbot : (⊥ : PrimeSpectrum R) ⤳ 𝒩.hom z := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨z', hzSpec, hz'⟩ := Flat.generalizingMap 𝒩.hom hbot
  let η : Spec (.of L) := (⊥ : PrimeSpectrum L)
  have hη : Spec.map (CommRingCat.ofHom (algebraMap R L)) η = 𝒩.hom z' := by
    rw [hz']
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ hInjective38
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' η hη.symm
  let e := 𝒩.isPullback.isoPullback
  have hy : 𝒩.generic2 (e.inv w) = z' := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw]
  rw [← hy] at hzSpec
  exact ((genericPoint_specializes (e.inv w)).map 𝒩.generic2.continuous).trans hzSpec

theorem localRing_eq_range_stalkMap {z : 𝒩.left} (h : genericPointImage 𝒩 ⤳ z) :
    𝒩.localSectionsAt z = Set.range (stalkToFunctionField 𝒩 h).hom := by
  ext x
  constructor
  · rintro ⟨U, hz, hUOpen, s, rfl⟩
    exact ⟨_, stalkToFunctionField_germ 𝒩 h U hz s⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    exact ⟨U, hz, ⟨⟨genericPoint _, h.mem_open U.isOpen hz⟩⟩, s, stalkToFunctionField_germ 𝒩 h U hz s⟩

theorem of_stalk_and_fraction_hypotheses (hI : StalkMapInjective) (hF : FunctionFieldFractionsOfStalk) (hS : StalksFormallySmooth) (hC : StalkMapCompatible) :
    localRingsAreSmooth := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 z
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  have h0 : (0 : 𝓞 L) ∉ S := fun h =>
    not_isUnit_zero (M₀ := R) (by simpa using IsLocalization.map_units R (⟨0, h⟩ : S))
  have hS0 : S ≤ nonZeroDivisors (𝓞 L) := le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS0
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R L
  have h := genericPoint_specializes2 𝒩 (IsFractionRing.injective R L) z
  let φ := (stalkToFunctionField 𝒩 h).hom
  have hc (r : R) : φ ((baseToStalk3 𝒩 z).hom r) = algebraMap L A.functionField2 (algebraMap R L r) :=
    hC L R A 𝒩 z h r
  have hPhiAlgMap (c : 𝓞 L) :
      φ ((baseToStalk3 𝒩 z).hom (algebraMap (𝓞 L) R c)) = algebraMap (𝓞 L) A.functionField2 c := by
    rw [hc, ← IsScalarTower.algebraMap_apply (𝓞 L) R L, ← IsScalarTower.algebraMap_apply (𝓞 L) L]
  let O : Subalgebra (𝓞 L) A.functionField2 :=
    { φ.range with algebraMap_mem' := fun c => ⟨_, hPhiAlgMap c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hI L R A 𝒩 z h (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  letI := stalkAlgebra4 𝒩 z
  letI : Algebra (𝓞 L) (𝒩.left.presheaf.stalk z) :=
    ((algebraMap R (𝒩.left.presheaf.stalk z)).comp (algebraMap (𝓞 L) R)).toAlgebra
  haveI : IsScalarTower (𝓞 L) R (𝒩.left.presheaf.stalk z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hE, hLoc⟩ := hS L R A 𝒩 z
  haveI : Algebra.EssFiniteType (𝓞 L) R := .of_isLocalization R S
  haveI : Algebra.FormallySmooth (𝓞 L) R := .of_isLocalization S
  haveI := Algebra.EssFiniteType.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  haveI := Algebra.FormallySmooth.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  let e : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 L] O :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g hg) fun c => Subtype.ext (hPhiAlgMap c)
  refine ⟨O, ⟨IsLocalRing.of_surjective' g hg.2, ?_, .of_surjective e.toAlgHom e.surjective, .of_equiv e⟩,
    ?_, fun r => ⟨_, hc r⟩⟩
  · refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := hF L R A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  · rw [localRing_eq_range_stalkMap 𝒩 h]
    rfl

end localRingsAreSmooth

public theorem local_rings_smooth : localRingsAreSmooth :=
  localRingsAreSmooth.of_stalk_and_fraction_hypotheses localRingsAreSmooth.stalk_map_injective localRingsAreSmooth.regular_fraction_on_affine2
    localRingsAreSmooth.stalks_formally_smooth localRingsAreSmooth.generic_stalk_map_algebraMap_compat

end ArithmeticCore.AbelianHeights2.Neron2
