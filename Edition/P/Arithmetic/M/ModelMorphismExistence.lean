/- Reading edition
Constructs proper morphisms between models when local rings map into each other, using the
valuative extension of generic points, uniqueness of maps to Spec ℚ, and dominance of
injective spectra.
-/

import P.Arithmetic.V.VarietyModelsAndCharts

noncomputable section
namespace ArithmeticCore.Pipeline.VarietyModels
open CategoryTheory AlgebraicGeometry SmoothCurveData

variable {F : Type} [Field F] (M : ProperIntegralModel F)

theorem exists_chart_adjoin_inv {U : M.X.Opens} {A : Subring F} (hU : M.IsAffineChart U A) {h : F} (hA : h ∈ A) (h0 : h ≠ 0) :
    ∃ O ≤ U, M.IsAffineChart O (Subring.closure (insert h⁻¹ A)) := by
  obtain ⟨χ, hχ, hr, hp⟩ := exists_openImmersion_of_chart M hU
  let h' : A := ⟨h, hA⟩
  let φ : Localization.Away h' →+* F := Localization.awayLift A.subtype h' (Ne.isUnit h0)
  let a := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away h'))) ≫ χ
  have e : ∀ x : A, φ (algebraMap A _ x) = x := fun x => IsLocalization.lift_eq _ x
  have key := isChart_preimage_openImmersion M (𝟙 _) a (CommRingCat.ofHom φ) (by
    rw [Category.comp_id, ← hp, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact e x)
  refine ⟨_, ?_, (show φ.range = _ from ?_) ▸ key⟩
  · rintro _ ⟨y, rfl⟩
    change _ ∈ (U : Set M.X)
    rw [← hr]
    exact ⟨_, rfl⟩
  have hi : φ (IsLocalization.Away.invSelf h') = h⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    change (h' : F) * _ = 1
    rw [← e h', ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj h' x
    have := congrArg φ hy
    rw [map_mul, map_pow, e, e, ← eq_div_iff (pow_ne_zero _ h0), div_eq_mul_inv, ← inv_pow] at this
    rw [this]
    exact mul_mem (Subring.subset_closure (.inr y.2)) (pow_mem (Subring.subset_closure (.inl rfl)) _)
  · rw [Subring.closure_le]
    rintro x (rfl | hx)
    · exact ⟨_, hi⟩
    · exact ⟨_, e ⟨x, hx⟩⟩

theorem spec_rat_hom_ext {R : CommRingCat.{0}} (f g : Spec R ⟶ Spec (.of ℚ)) : f = g := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective f
  obtain ⟨g, rfl⟩ := Spec.map_surjective g
  congr 1
  ext1
  exact RingHom.ext_rat _ _

theorem extend2 {X Y S : Scheme.{0}} [IsIntegral X] [Y.IsSeparated] (s : X ⟶ S) (t : Y ⟶ S) [LocallyOfFiniteType t]
    (p : Spec X.functionField ⟶ Y) (hg : p ≫ t = X.fromSpecStalk (genericPoint X) ≫ s)
    (lift : ∀ x : X, ∃ l : Spec (X.presheaf.stalk x) ⟶ Y,
      Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)) ≫ l = p ∧
        l ≫ t = X.fromSpecStalk x ≫ s) : ∃ π : X ⟶ Y, X.fromSpecStalk (genericPoint X) ≫ π = p := by
  let φ := Scheme.RationalMap.ofFunctionField s t p hg
  have hφ : φ.fromFunctionField = p := Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  have hdom : φ.domain = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨l, hLiftSpec, hLiftComp⟩ := lift x
    let P := Scheme.PartialMap.ofFromSpecStalk s t l hLiftComp
    have hx : x ∈ P.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    refine Scheme.RationalMap.mem_domain.mpr ⟨P, hx, ?_⟩
    refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
    rw [hφ, Scheme.RationalMap.fromFunctionField_toRationalMap]
    have hl := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk s t l hLiftComp
    dsimp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem] at hl ⊢
    rw [exists_morphism_of_field_embedding.generic_stalk_factors_on_open _ hx, Category.assoc, hl]
    exact hLiftSpec
  let Q := φ.toPartialMap
  have hQ : Q.domain = ⊤ := hdom
  have : IsIso Q.domain.ι := by
    rw [← X.isoOfEq_hom_ι hQ]
    have : IsIso (⊤ : X.Opens).ι := show IsIso X.topIso.hom from inferInstance
    infer_instance
  refine ⟨inv Q.domain.ι ≫ Q.hom, ?_⟩
  have hη : genericPoint X ∈ Q.domain := hQ ▸ trivial
  rw [← Q.domain.fromSpecStalkOfMem_ι _ hη, Category.assoc, IsIso.hom_inv_id_assoc, ← hφ,
    ← φ.toRationalMap_toPartialMap, Scheme.RationalMap.fromFunctionField_toRationalMap]
  rfl

theorem isDominant_spec_of_injective {R : CommRingCat.{0}} (f : R ⟶ .of F) (h : Function.Injective f) :
    IsDominant (Spec.map f) := by
  refine ⟨?_⟩
  change DenseRange (PrimeSpectrum.comap f.hom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).1 h]
  exact bot_le

theorem exists_compatible_morphism {F' : Type} [Field F'] (i : F →+* F') (M' : ProperIntegralModel F')
    (h : ∀ y, ∃ U A, M.IsAffineChart U A ∧ A.map i ≤ M'.CoordPolynomial y) :
    ∃ π : M'.X ⟶ M.X, IsProper π ∧ point2 M' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ point2 M := by
  have lift (y : M'.X) : ∃ l : Spec (M'.X.presheaf.stalk y) ⟶ M.X,
      Spec.map (compare_of_coordinate_dependence M' y) ≫ l = Spec.map (CommRingCat.ofHom i) ≫ point2 M := by
    obtain ⟨U, A, hU, hA⟩ := h y
    obtain ⟨χ, -, -, hp⟩ := exists_openImmersion_of_chart M hU
    let e := RingEquiv.ofBijective (compare_of_coordinate_dependence M' y).hom.rangeRestrict
      ⟨fun a b h => stalkToField_injective M' y (congrArg Subtype.val h), (compare_of_coordinate_dependence M' y).hom.rangeRestrict_surjective⟩
    let ψ : A →+* (compare_of_coordinate_dependence M' y).hom.range := (i.comp A.subtype).codRestrict _ fun a => (mem_local_ring_iff_exists_stalk_element M').1 (hA ⟨a, a.2, rfl⟩)
    let ψ' : CommRingCat.of A ⟶ M'.X.presheaf.stalk y := CommRingCat.ofHom (e.symm.toRingHom.comp ψ)
    refine ⟨Spec.map ψ' ≫ χ, ?_⟩
    rw [← hp, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext a
    exact congrArg Subtype.val (e.apply_symm_apply (ψ a))
  obtain ⟨p, hp⟩ := lift (genericPoint M'.X)
  have hl : compare_of_coordinate_dependence M' (genericPoint M'.X) = copyIndex M' := by
    rw [compare_of_coordinate_dependence, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  rw [hl] at hp
  have := isDominant_spec_of_injective (copyIndex M') M'.ι.injective
  obtain ⟨π, hπ⟩ := extend2 M'.b M.b p (spec_rat_hom_ext _ _) fun y => by
    obtain ⟨l, hl⟩ := lift y
    refine ⟨l, ext_of_isDominant (Spec.map (copyIndex M')) ?_, spec_rat_hom_ext _ _⟩
    rw [hp, ← hl, compare_of_coordinate_dependence, Spec.map_comp, Category.assoc]
  have e : π ≫ M.b = M'.b := ext_of_isDominant (point2 M') (spec_rat_hom_ext _ _)
  have : IsProper (π ≫ M.b) := e ▸ inferInstance
  exact ⟨π, .of_comp π M.b, by rw [point2, Category.assoc, hπ, hp]⟩

end ArithmeticCore.Pipeline.VarietyModels
