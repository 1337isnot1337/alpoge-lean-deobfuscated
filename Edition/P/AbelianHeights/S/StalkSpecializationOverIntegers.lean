/- Reading edition
Computes stalk morphisms of a model over a ring of integers through spectra and prime
ideal pullbacks, then proves the generic fiber specialization statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.S.SmoothLocalRingsOfModels
public import P.AbelianHeights.S.SmoothFiberValuationPrime
public import P.AbelianHeights.P.PlaceValuationSubringCharacterization
public import P.AbelianHeights.A.ArtinianSmoothLocalField

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semistable2

namespace GenericFiberSpecialization

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing Neron2 Neron2.localRingsAreSmooth

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety2 L} (𝒩 : ImportedSmoothModel A R)

theorem fromSpecStalk_comp_hom (z : 𝒩.left) :
    𝒩.left.fromSpecStalk z ≫ 𝒩.hom = Spec.map (baseToStalk3 𝒩 z) := by
  rw [← cancel_mono (Spec (.of R)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  simp [baseToStalk3]

theorem hom_fromSpecStalk_asIdeal (z : 𝒩.left) (p : PrimeSpectrum (𝒩.left.presheaf.stalk z)) :
    (𝒩.hom (𝒩.left.fromSpecStalk z p)).asIdeal = p.asIdeal.comap (baseToStalk3 𝒩 z).hom := by
  show ((𝒩.left.fromSpecStalk z ≫ 𝒩.hom) p).asIdeal = _
  rw [fromSpecStalk_comp_hom]
  rfl

end GenericFiberSpecialization

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing Neron2 Neron2.localRingsAreSmooth
  GenericFiberSpecialization

public theorem generic_specialization_holds : GenericSpecializationStep := by
  intro _ K _ _ A 𝒩 w z hz hgen
  have h := genericPoint_specializes2 𝒩 (IsFractionRing.injective (𝓞 K) K) z
  let φ := (stalkToFunctionField 𝒩 h).hom
  have hinj : Function.Injective φ := stalk_map_injective K (𝓞 K) A 𝒩 z h
  have hc (r : 𝓞 K) : φ ((baseToStalk3 𝒩 z).hom r) = algebraMap (𝓞 K) A.functionField2 r := by
    rw [generic_stalk_map_algebraMap_compat K (𝓞 K) A 𝒩 z h r, ← IsScalarTower.algebraMap_apply]
  let O : Subalgebra (𝓞 K) A.functionField2 := { φ.range with algebraMap_mem' := fun c => ⟨_, hc c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  let e : 𝒩.left.presheaf.stalk z ≃+* O := RingEquiv.ofBijective g hg
  have hHomAlg (r : 𝓞 K) : e ((baseToStalk3 𝒩 z).hom r) = algebraMap (𝓞 K) O r := Subtype.ext (hc r)
  haveI : IsLocalRing O := .of_surjective' g hg.2
  letI := stalkAlgebra4 𝒩 z
  obtain ⟨hE, hEquiv⟩ := stalks_formally_smooth K (𝓞 K) A 𝒩 z
  let eA : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 K] O := AlgEquiv.ofRingEquiv (f := e) hHomAlg
  haveI hNondegCoords : Algebra.EssFiniteType (𝓞 K) O := .of_surjective eA.toAlgHom eA.surjective
  haveI hSmooth18 : Algebra.FormallySmooth (𝓞 K) O := .of_equiv eA
  have hmax : (maximalIdeal (𝒩.left.presheaf.stalk z)).comap (baseToStalk3 𝒩 z).hom = w.asIdeal := by
    have := hom_fromSpecStalk_asIdeal 𝒩 z (closedPoint _)
    rw [Scheme.fromSpecStalk_closedPoint, hz] at this
    exact this.symm
  have hMaxIdealMap (r : 𝓞 K) (hr : r ∈ w.asIdeal) : algebraMap (𝓞 K) O r ∈ maximalIdeal O := by
    rw [← hmax, Ideal.mem_comap] at hr
    rw [← hHomAlg, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact hr
  have hMapNeTop : w.asIdeal.map (algebraMap (𝓞 K) O) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top (Ideal.map_le_iff_le_comap.mpr hMaxIdealMap)
  have hInjFF : Function.Injective (algebraMap (𝓞 K) A.functionField2) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K A.functionField2]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨P, hP, hPComap, hPSpec⟩ := chartBaseChangeStable.smooth_fiber_prime_valuation_ring chartBaseChangeStable.artinian_smooth_local_isField (𝓞 K) A.functionField2 O
    w.asIdeal hInjFF w.isMaximal w.ne_bot (Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot) hSmooth18 hNondegCoords hMapNeTop
  have hPMax : P = maximalIdeal O := by
    refine le_antisymm (le_maximalIdeal hP.ne_top) fun x hx => ?_
    obtain ⟨s, rfl⟩ := e.surjective x
    let p : PrimeSpectrum (𝒩.left.presheaf.stalk z) := ⟨P.comap (e : 𝒩.left.presheaf.stalk z →+* O), Ideal.comap_isPrime _ _⟩
    have hpz : 𝒩.left.fromSpecStalk z p ⤳ z := by
      have : 𝒩.left.fromSpecStalk z p ∈ Set.range (𝒩.left.fromSpecStalk z) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hHomEq : 𝒩.hom (𝒩.left.fromSpecStalk z p) = 𝒩.hom z := by
      apply PrimeSpectrum.ext
      rw [hom_fromSpecStalk_asIdeal, hz, ← hPComap, Ideal.comap_comap]
      congr 1
      exact RingHom.ext hHomAlg
    have hyz : 𝒩.left.fromSpecStalk z p = 𝒩.left.fromSpecStalk z (closedPoint _) :=
      (hgen _ hpz hHomEq).trans Scheme.fromSpecStalk_closedPoint.symm
    have hp : P.comap (e : 𝒩.left.presheaf.stalk z →+* O) = maximalIdeal (𝒩.left.presheaf.stalk z) :=
      congrArg PrimeSpectrum.asIdeal ((𝒩.left.fromSpecStalk z).isEmbedding.injective hyz)
    have hs : s ∈ maximalIdeal (𝒩.left.presheaf.stalk z) := by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e]
      exact hx
    rw [← hp] at hs
    exact hs
  subst hPMax
  have hPrimeComplLe : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx => by
    simpa [IsUnit.mem_submonoid_iff, Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx
  let eL : O ≃ₐ[O] Localization.AtPrime (maximalIdeal O) := IsLocalization.atUnits O _ hPrimeComplLe
  haveI : ValuationRing O :=
    { cond' := fun a b => by
        obtain ⟨c, hc⟩ := PreValuationRing.cond' (eL a) (eL b)
        refine ⟨eL.symm c, ?_⟩
        rcases hc with hc | hc
        · left; apply eL.injective; simpa using hc
        · right; apply eL.injective; simpa using hc }
  haveI : IsFractionRing O A.functionField2 := by
    refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := regular_fraction_on_affine2 K (𝓞 K) A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  have hMemOrInv (x : A.functionField2) : x ∈ O ∨ x⁻¹ ∈ O := by
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨y, hy⟩ | ⟨y, hy⟩
    · left; rw [← hy]; exact y.2
    · right; rw [← hy]; exact y.2
  let V : ValuationSubring K :=
    { O.toSubring.comap (algebraMap K A.functionField2) with
      mem_or_inv_mem' := fun c => by
        change algebraMap K A.functionField2 c ∈ O ∨ algebraMap K A.functionField2 c⁻¹ ∈ O
        rw [map_inv₀]
        exact hMemOrInv _ }
  have hV : ∀ c : K, c ∈ V ↔ w.valuation K c ≤ 1 := by
    refine chartBaseChangeStable.valuation_subring_eq_place_ring K w V (fun r => ?_) fun r hr x hx hrx => ?_
    · change algebraMap K A.functionField2 (algebraMap (𝓞 K) K r) ∈ O
      rw [← IsScalarTower.algebraMap_apply]
      exact O.algebraMap_mem r
    · have hx' : algebraMap K A.functionField2 x ∈ O := hx
      refine hMaxIdealMap r hr (isUnit_iff_exists_inv.mpr ⟨⟨_, hx'⟩, Subtype.ext ?_⟩)
      change algebraMap (𝓞 K) A.functionField2 r * algebraMap K A.functionField2 x = 1
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_mul,
        show algebraMap (𝓞 K) K r * x = 1 from hrx, map_one]
  refine ⟨O, ?_, ⟨hMemOrInv, hNondegCoords, hSmooth18⟩, hV⟩
  rw [localRing_eq_range_stalkMap 𝒩 h]
  rfl

end ArithmeticCore.AbelianHeights2.Semistable2
