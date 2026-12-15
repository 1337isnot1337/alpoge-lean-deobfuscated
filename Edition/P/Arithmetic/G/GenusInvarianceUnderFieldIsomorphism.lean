/- Reading edition
Transports Kähler differentials along a field isomorphism twisted by a constant
automorphism, preserving regular differentials, and concludes the curve function field
property and genus are invariant under such isomorphisms.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace FieldIsoInvariance

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private def isoSymm (φ : SemilinearFieldIso k F F') : SemilinearFieldIso k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

private def pulledDifferentials (_φ : SemilinearFieldIso k F F') : Type := Ω[F'⁄k]

noncomputable local instance (φ : SemilinearFieldIso k F F') : AddCommGroup (pulledDifferentials φ) :=
  inferInstanceAs (AddCommGroup Ω[F'⁄k])

noncomputable local instance (φ : SemilinearFieldIso k F F') : Module F (pulledDifferentials φ) :=
  Module.compHom Ω[F'⁄k] φ.σ.toRingHom

noncomputable local instance (φ : SemilinearFieldIso k F F') : Module k (pulledDifferentials φ) :=
  Module.compHom Ω[F'⁄k] φ.τ.toRingHom

local instance (φ : SemilinearFieldIso k F F') : IsScalarTower k F (pulledDifferentials φ) where
  smul_assoc c a := by
    show ∀ m : Ω[F'⁄k], φ.σ (c • a) • m = φ.τ c • (φ.σ a • m)
    intro m
    rw [Algebra.smul_def, map_mul, φ.comm, mul_smul, algebraMap_smul]

private noncomputable def transportDerivation2 (φ : SemilinearFieldIso k F F') : Derivation k F (pulledDifferentials φ) where
  toFun a := (KaehlerDifferential.D k F' (φ.σ a) : Ω[F'⁄k])
  map_add' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a + b)) : Ω[F'⁄k]) =
      KaehlerDifferential.D k F' (φ.σ a) + KaehlerDifferential.D k F' (φ.σ b)
    rw [map_add, map_add]
  map_smul' c a := by
    show (KaehlerDifferential.D k F' (φ.σ (c • a)) : Ω[F'⁄k]) =
      φ.τ c • KaehlerDifferential.D k F' (φ.σ a)
    rw [Algebra.smul_def, map_mul, φ.comm, ← Algebra.smul_def, Derivation.map_smul]
  map_one_eq_zero' := by
    show (KaehlerDifferential.D k F' (φ.σ 1) : Ω[F'⁄k]) = 0
    rw [map_one, Derivation.map_one_eq_zero]
  leibniz' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a * b)) : Ω[F'⁄k]) =
      φ.σ a • KaehlerDifferential.D k F' (φ.σ b) + φ.σ b • KaehlerDifferential.D k F' (φ.σ a)
    rw [map_mul, Derivation.leibniz]

private noncomputable def mapDifferential (φ : SemilinearFieldIso k F F') (ω : Ω[F⁄k]) : Ω[F'⁄k] :=
  (transportDerivation2 φ).liftKaehlerDifferential ω

private theorem mapDifferential_D (φ : SemilinearFieldIso k F F') (s : F) :
    mapDifferential φ (KaehlerDifferential.D k F s) = KaehlerDifferential.D k F' (φ.σ s) :=
  (transportDerivation2 φ).liftKaehlerDifferential_comp_D s

private theorem mapDifferential_zero (φ : SemilinearFieldIso k F F') : mapDifferential φ 0 = 0 :=
  map_zero (transportDerivation2 φ).liftKaehlerDifferential

private theorem mapDifferential_add (φ : SemilinearFieldIso k F F') (ω η : Ω[F⁄k]) :
    mapDifferential φ (ω + η) = mapDifferential φ ω + mapDifferential φ η :=
  map_add (transportDerivation2 φ).liftKaehlerDifferential ω η

private theorem mapDifferential_smul (φ : SemilinearFieldIso k F F') (a : F) (ω : Ω[F⁄k]) :
    mapDifferential φ (a • ω) = φ.σ a • mapDifferential φ ω :=
  (transportDerivation2 φ).liftKaehlerDifferential.map_smul a ω

private theorem mapDifferential_const_smul (φ : SemilinearFieldIso k F F') (c : k) (ω : Ω[F⁄k]) :
    mapDifferential φ (c • ω) = φ.τ c • mapDifferential φ ω := by
  rw [← algebraMap_smul F c ω, mapDifferential_smul, φ.comm, algebraMap_smul]

private theorem mapDifferential_leftInverse (φ : SemilinearFieldIso k F F') (ψ : SemilinearFieldIso k F' F)
    (h : ∀ a, ψ.σ (φ.σ a) = a) (ω : Ω[F⁄k]) : mapDifferential ψ (mapDifferential φ ω) = ω := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [mapDifferential_D, mapDifferential_D, h]
  | zero => rw [mapDifferential_zero, mapDifferential_zero]
  | add x y _ _ hx hy => rw [mapDifferential_add, mapDifferential_add, hx, hy]
  | smul a x _ hx => rw [mapDifferential_smul, mapDifferential_smul, h, hx]

private def regularDifferentials5 (k F : Type) [Field k] [Field F] [Algebra k F] : Set (Ω[F⁄k]) :=
  {ω | ∀ P : Place5 k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

private theorem mapDifferential_mem_regular (φ : SemilinearFieldIso k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ regularDifferentials5 k F) : mapDifferential φ ω ∈ regularDifferentials5 k F' := by
  intro P'
  have hR : ∀ r : F, r ∈ (P'.mapPlace (isoSymm φ)).R → φ.σ r ∈ P'.R := by
    intro r hr
    rw [Place5.mapPlace, ValuationSubring.mem_comap] at hr
    simpa [isoSymm] using hr
  refine AddSubmonoid.closure_induction (motive := fun x _ => mapDifferential φ x ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P'.R, ∃ s ∈ P'.R, η = r • KaehlerDifferential.D k F' s}) ?_ ?_ ?_
    (hω (P'.mapPlace (isoSymm φ)))
  · rintro x ⟨r, hr, s, hs, rfl⟩
    rw [mapDifferential_smul, mapDifferential_D]
    exact AddSubmonoid.subset_closure ⟨φ.σ r, hR r hr, φ.σ s, hR s hs, rfl⟩
  · rw [mapDifferential_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [mapDifferential_add]
    exact add_mem hx hy

private theorem mapDifferential_mem_regularSpan (φ : SemilinearFieldIso k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ regularDifferentials4 k F) : mapDifferential φ ω ∈ regularDifferentials4 k F' := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (mapDifferential_mem_regular φ hx)
  | zero => rw [mapDifferential_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mapDifferential_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mapDifferential_const_smul]; exact Submodule.smul_mem _ _ hx

private noncomputable def regularDifferentialsEquiv (φ : SemilinearFieldIso k F F') : regularDifferentials4 k F ≃+ regularDifferentials4 k F' where
  toFun ω := ⟨mapDifferential φ ω, mapDifferential_mem_regularSpan φ ω.2⟩
  invFun η := ⟨mapDifferential (isoSymm φ) η, mapDifferential_mem_regularSpan (isoSymm φ) η.2⟩
  left_inv ω := Subtype.ext (mapDifferential_leftInverse φ (isoSymm φ) φ.σ.symm_apply_apply ω)
  right_inv η := Subtype.ext (mapDifferential_leftInverse (isoSymm φ) φ φ.σ.apply_symm_apply η)
  map_add' ω η := Subtype.ext (mapDifferential_add φ ω η)

private theorem genus_eq_of_equiv (φ : SemilinearFieldIso k F F') : genus2 k F' = genus2 k F := by
  unfold genus2
  rw [Module.finrank, Module.finrank,
    rank_eq_of_equiv_equiv φ.τ (regularDifferentialsEquiv φ) φ.τ.bijective fun c ω => Subtype.ext
      (mapDifferential_const_smul φ c ω)]

private theorem map_mem_adjoin_singleton (φ : SemilinearFieldIso k F F') (x : F) {a : F}
    (ha : a ∈ IntermediateField.adjoin k {x}) :
    φ.σ a ∈ IntermediateField.adjoin k {φ.σ x} := by
  let L : IntermediateField k F :=
    ((IntermediateField.adjoin k {φ.σ x}).toSubfield.comap φ.σ.toRingHom).toIntermediateField
      fun c => by
        show φ.σ (algebraMap k F c) ∈ IntermediateField.adjoin k {φ.σ x}
        rw [φ.comm]
        exact IntermediateField.algebraMap_mem _ _
  have hle : IntermediateField.adjoin k {x} ≤ L := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin k {φ.σ x} (Set.mem_singleton _)
  exact hle ha

private theorem transcendental_map (φ : SemilinearFieldIso k F F') {x : F} (hx : Transcendental k x) :
    Transcendental k (φ.σ x) := by
  rintro ⟨p, hp, hpx⟩
  apply hx
  refine ⟨p.map φ.τ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.τ.symm.injective).mpr hp, ?_⟩
  apply φ.σ.injective
  have hcomp : φ.σ.toRingHom.comp ((algebraMap k F).comp φ.τ.symm.toRingHom) = algebraMap k F' := by
    ext c
    simp [φ.comm]
  change φ.σ.toRingHom (Polynomial.aeval x (p.map φ.τ.symm.toRingHom)) = φ.σ 0
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp,
    ← Polynomial.aeval_def]
  exact hpx

private theorem isCurveFunctionField_of_iso [hF : IsCurveFunctionField k F] (φ : SemilinearFieldIso k F F') : IsCurveFunctionField k F' := by
  obtain ⟨x, hx, hfin⟩ := hF.exists_transcendental5
  refine ⟨hF.isAlgClosed2, hF.charZero3, φ.σ x, transcendental_map φ hx, ?_⟩
  have hAdjoin : ∀ b ∈ IntermediateField.adjoin k {φ.σ x},
      φ.σ.symm b ∈ IntermediateField.adjoin k {x} := fun b hb => by
    have := map_mem_adjoin_singleton (isoSymm φ) (φ.σ x) hb
    simpa [isoSymm] using this
  let restr : IntermediateField.adjoin k {x} →+* IntermediateField.adjoin k {φ.σ x} :=
    φ.σ.toRingHom.restrict _ _ fun a ha => map_mem_adjoin_singleton φ x ha
  have hbij : Function.Bijective restr := by
    refine ⟨fun a b hab => Subtype.ext (φ.σ.injective (congrArg Subtype.val hab)), fun b => ?_⟩
    exact ⟨⟨φ.σ.symm b, hAdjoin b b.2⟩, Subtype.ext (φ.σ.apply_symm_apply b)⟩
  have hrank := rank_eq_of_equiv_equiv restr φ.σ.toAddEquiv hbij fun a m => by
    show φ.σ ((a : F) * m) = φ.σ (a : F) * φ.σ m
    exact map_mul φ.σ (a : F) m
  have hlt : Module.rank (IntermediateField.adjoin k {x}) F < Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr hfin
  rw [hrank] at hlt
  exact Module.rank_lt_aleph0_iff.mp hlt

end FieldIsoInvariance

theorem genus_invariant_of_iso : PlaceTransportConsequenceStep := by
  intro _ _ k F F' _ _ _ _ _ _ φ
  exact ⟨FieldIsoInvariance.isCurveFunctionField_of_iso φ, FieldIsoInvariance.genus_eq_of_equiv φ⟩

end ArithmeticCore.ValuedFunctionFields
