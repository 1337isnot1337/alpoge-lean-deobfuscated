/- Reading edition
Proves separatedness and gluing criteria for affine open covers of schemes, builds
two-chart affine covers of smooth curves from integral closures of a transcendental
function, and produces open immersions for variety charts.
-/

import P.Arithmetic.H.HypothesisBundleChainSecondHalf

noncomputable section
namespace ArithmeticCore.Pipeline.FiberRealization
open coordinateData.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry SmoothCurveData Limits
open scoped Classical

theorem spec_map_comp_of_pointwise_eq {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spec g ≫ spec f = spec (g.comp f) := (Spec.map_comp _ _).symm

theorem isDominant_fromSpecStalk {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (h : Function.Injective f) :
    IsDominant (spec f) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2
      (by rw [(RingHom.injective_iff_ker_eq_bot f).1 h]; exact bot_le)⟩

theorem point_ext2 {A M : Type} [CommRing A] [Field M] (j : A →+* M) (h : Function.Injective j) {Z : Scheme.{0}}
    [Z.IsSeparated] {f g : Spec (.of A) ⟶ Z} (e : spec j ≫ f = spec j ≫ g) : f = g := by
  have := isDominant_fromSpecStalk j h
  have : IsDomain (CommRingCat.of A) := h.isDomain j
  exact ext_of_isDominant (spec j) e

theorem cutOutInDegree_embed {X : Scheme.{0}} {A : CommRingCat.{0}} (t : X ⟶ Spec A) [IsSeparated t] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from t]; infer_instance⟩

theorem is_iso_spec_ring_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) : IsIso (spec e.toRingHom) := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom
  infer_instance

theorem exists_differential_equiv_rat {A F : Type} [CommRing A] [Field F] (j : A →+* F) (h : Function.Injective j) (S : Subring F)
    (hS : Set.range j = S) : ∃ e : A ≃+* S, S.subtype.comp e.toRingHom = j := by
  have m : ∀ a, j a ∈ S := fun a => by rw [← SetLike.mem_coe, ← hS]; exact ⟨a, rfl⟩
  refine ⟨.ofBijective (j.codRestrict S m) ⟨fun a b e => h (congrArg Subtype.val e), fun s => ?_⟩, rfl⟩
  obtain ⟨a, e⟩ : s.1 ∈ Set.range j := hS ▸ s.2
  exact ⟨a, Subtype.ext e⟩

variable {M ι : Type} [Field M] {A : ι → Subring M}

structure CompatibleAffineOpenCover (Y : Scheme.{0}) (w : ∀ b, Spec (.of (A b)) ⟶ Y) : Prop where
  isOpen : ∀ b, IsOpenImmersion (w b)
  cover : ∀ y, ∃ b q, w b q = y
  agree : ∀ b b', spec (A b).subtype ≫ w b = spec (A b').subtype ≫ w b'

theorem CompatibleAffineOpenCover.exists_lift_of_compatible {Y Z : Scheme.{0}} [Z.IsSeparated] {w : ∀ b, Spec (.of (A b)) ⟶ Y} (h : CompatibleAffineOpenCover Y w)
    (g : ∀ b, Spec (.of (A b)) ⟶ Z) (e : ∀ b b', spec (A b).subtype ≫ g b = spec (A b').subtype ≫ g b') :
    ∃ f : Y ⟶ Z, ∀ b, w b ≫ f = g b := by
  have := h.isOpen
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι _ w h.cover h.isOpen
  have H : ∀ b b', pullback.fst (w b) (w b') ≫ g b = pullback.snd _ _ ≫ g b' := fun b b' => by
    let l : Spec (.of M) ⟶ pullback (w b) (w b') := pullback.lift _ _ (h.agree b b')
    have : IsDominant (l ≫ pullback.fst (w b) (w b')) := by
      rw [pullback.lift_fst]; exact isDominant_fromSpecStalk _ Subtype.val_injective
    have := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst (w b) (w b'))
    have := isReduced_of_isOpenImmersion (pullback.fst (w b) (w b'))
    refine ext_of_isDominant l ?_
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, e b b']
  exact ⟨𝒰.glueMorphisms g H, fun b => 𝒰.ι_glueMorphisms g H b⟩

theorem CompatibleAffineOpenCover.ext {Y Z : Scheme.{0}} {w : ∀ b, Spec (.of (A b)) ⟶ Y} (h : CompatibleAffineOpenCover Y w) {f g : Y ⟶ Z}
    (e : ∀ b, w b ≫ f = w b ≫ g) : f = g :=
  Scheme.Cover.hom_ext (Scheme.Cover.mkOfCovers ι _ w h.cover h.isOpen : Y.OpenCover) f g e

theorem CompatibleAffineOpenCover.isomorphism_properties {Y Z : Scheme.{0}} [Y.IsSeparated] [Z.IsSeparated] {w : ∀ b, Spec (.of (A b)) ⟶ Y}
    {w' : ∀ b, Spec (.of (A b)) ⟶ Z} (h : CompatibleAffineOpenCover Y w) (h' : CompatibleAffineOpenCover Z w') : ∃ e : Y ≅ Z, ∀ b, w b ≫ e.hom = w' b := by
  obtain ⟨f, hf⟩ := h.exists_lift_of_compatible w' h'.agree
  obtain ⟨g, hg⟩ := h'.exists_lift_of_compatible w h.agree
  exact ⟨⟨f, g, h.ext fun b => by rw [reassoc_of% hf, hg, Category.comp_id],
    h'.ext fun b => by rw [reassoc_of% hg, hf, Category.comp_id]⟩, hf⟩

theorem gen_congr {E R : Type} [Field E] [Algebra E M] [CommRing R] [Algebra R M]
    (h : Set.range (algebraMap R M) = Set.range (algebraMap E M)) (s : Set M) :
    gen (⊤ : Subring E) s = (Algebra.adjoin R s).toSubring := by
  rw [Algebra.adjoin_eq_ring_closure, h, gen, Subring.coe_top, Set.image_univ]

theorem mem_integral_closure_top_iff {E R : Type} [Field E] [Algebra E M] [CommRing R] [Algebra R M]
    (h : Set.range (algebraMap R M) = Set.range (algebraMap E M)) (x y : M) :
    y ∈ hScaleBound10 (⊤ : Subring E) x ↔ y ∈ integralClosureAdjoin R x := by
  rw [mem_integralClosureOfGenerator_iff, gen_congr h]; rfl

theorem exists_smooth_curve_affine_cover {E : Type} [Field E] [CharZero E] (C : SmoothCurveData E) (x : C.field) (hx : Transcendental E x) :
    ∃ w : ∀ b : Bool, Spec (.of (hScaleBound10 (⊤ : Subring E) (if b then x⁻¹ else x))) ⟶ C.X, CompatibleAffineOpenCover C.X w ∧
      ∀ b, C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ w b := by
  obtain ⟨G⟩ := weighted_copy_family_properties.hGlobalMatrixApproximationBound (⊤ : ValuationSubring E) C.field x hx.ne_zero
  obtain ⟨i, hi, ha⟩ := local_reduction_input_of_prereqs weighted_copy_family_properties.toCurveArithmeticPrerequisites E C ⊤ x G hx
  have hb := ha.trans (local_reduction_compatibility.generic_chart_maps_eq G)
  have : IsIso (spec (⊤ : ValuationSubring E).subtype) := is_iso_spec_ring_equiv (.ofBijective (⊤ : ValuationSubring E).subtype
    ⟨Subtype.val_injective, fun a => ⟨⟨a, trivial⟩, rfl⟩⟩)
  have : IsIso i := hi.isIso_fst_of_isIso
  have hr : Set.range (algebraMap (⊤ : ValuationSubring E) C.field) = Set.range (algebraMap E C.field) :=
    Set.ext fun y => ⟨fun ⟨a, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨⟨a, trivial⟩, e⟩⟩
  have key : ∀ (φ : C.field) (a : Spec (.of (integralClosureAdjoin (⊤ : ValuationSubring E) φ)) ⟶ G.X), IsOpenImmersion a →
      C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (integralClosureAdjoin _ φ).val.toRingHom ≫ a →
      ∃ w : Spec (.of (hScaleBound10 (⊤ : Subring E) φ)) ⟶ C.X, IsOpenImmersion w ∧ (∀ y, i y ∈ Set.range a → ∃ q, w q = y) ∧
        C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ w := fun φ a _ h => by
    obtain ⟨e, he⟩ := exists_differential_equiv_rat (integralClosureAdjoin (⊤ : ValuationSubring E) φ).val.toRingHom Subtype.val_injective
      (hScaleBound10 (⊤ : Subring E) φ) (Set.ext fun y => ⟨fun ⟨z, e⟩ => (mem_integral_closure_top_iff hr φ y).2 (e ▸ z.2),
        fun m => ⟨⟨y, (mem_integral_closure_top_iff hr φ y).1 m⟩, rfl⟩⟩)
    have := is_iso_spec_ring_equiv e
    refine ⟨spec e.toRingHom ≫ a ≫ inv i, inferInstance, fun y ⟨q, hq⟩ => ?_, ?_⟩
    · obtain ⟨q', rfl⟩ := (spec e.toRingHom).surjective q
      refine ⟨q', i.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hq]; rfl
    · rw [← Category.assoc, spec_map_comp_of_pointwise_eq, he, ← reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨w, o, c, g⟩ := key x G.a G.openImmersionLeft ha
  obtain ⟨w', o', c', g'⟩ := key x⁻¹ G.b G.openImmersionRight hb
  let v : ∀ b : Bool, Spec (.of (hScaleBound10 (⊤ : Subring E) (if b then x⁻¹ else x))) ⟶ C.X := fun b => Bool.rec w w' b
  have hg : ∀ b, C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ v b := fun b => Bool.rec g g' b
  refine ⟨v, ⟨fun b => Bool.rec o o' b, fun y => ?_, fun b b' => (hg b).symm.trans (hg b')⟩, hg⟩
  rcases (G.cover ▸ Set.mem_univ (i y) : i y ∈ Set.range G.a ∪ Set.range G.b) with h | h
  · exact ⟨false, c y h⟩
  · exact ⟨true, c' y h⟩

theorem preimage_basic_open_iff_is_unit {F : Type} [Field F] (V : ProperIntegralModel F) (y : V.X) (g : V.X.functionField) :
    IsSubringUnit (V.CoordPolynomial y) (V.ι g) ↔ IsUnitAt2 y g := by
  have m : ∀ g, V.ι g ∈ V.CoordPolynomial y ↔ g ∈ localRing2 y := fun g =>
    ⟨fun ⟨g', h, e⟩ => V.ι.injective e ▸ h, fun h => ⟨g, h, rfl⟩⟩
  rw [IsSubringUnit, IsUnitAt2, ← map_inv₀, m, m, _root_.map_ne_zero]

theorem exists_chart_open_immersion {F : Type} [Field F] (V : ProperIntegralModel F) {U : V.X.Opens} {B : Subring F} (h : V.IsAffineChart U B) :
    ∃ u : Spec (.of B) ⟶ V.X, IsOpenImmersion u ∧ Set.range u = U ∧
      spec B.subtype ≫ u = spec V.ι ≫ V.X.fromSpecStalk (genericPoint V.X) ∧
        ∀ (q : PrimeSpectrum B) (a : B), IsSubringUnit (V.CoordPolynomial (u q)) a.1 ↔ a ∉ q.asIdeal := by
  obtain ⟨hU, hg, hB, -⟩ := h
  obtain ⟨e, he⟩ := exists_differential_equiv_rat (V.ι.comp (V.X.presheaf.germ U _ hg).hom)
    (V.ι.injective.comp (germ_injective_of_isIntegral V.X _ hg)) B (by
      rw [← hB]; exact Set.ext fun y => ⟨fun ⟨a, e⟩ => ⟨_, ⟨hg, a, rfl⟩, e⟩, fun ⟨_, ⟨_, a, rfl⟩, e⟩ => ⟨a, e⟩⟩)
  have := is_iso_spec_ring_equiv e
  have hr : Set.range (spec e.toRingHom ≫ hU.fromSpec) = U := by
    rw [← hU.range_fromSpec, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (spec e.toRingHom).surjective.range_comp _
  refine ⟨spec e.toRingHom ≫ hU.fromSpec, inferInstance, hr, ?_, fun q a => ?_⟩
  · rw [← Category.assoc, spec_map_comp_of_pointwise_eq, he, ← hU.fromSpecStalk_eq_fromSpecStalk hg, IsAffineOpen.fromSpecStalk,
      ← spec_map_comp_of_pointwise_eq, Category.assoc]; rfl
  · obtain ⟨s, rfl⟩ := e.surjective a
    have e1 : (e s).1 = V.ι (V.X.presheaf.germ U _ hg s) := RingHom.congr_fun he s
    rw [e1, preimage_basic_open_iff_is_unit, (((MainAssembly.copy_family_assembly WeightedCopyFamily.slope_one_ingredients weighted_copy_family_properties).localEquation V.X).2.2 U hg s _
      (by rw [← SetLike.mem_coe, ← hr]; exact ⟨q, rfl⟩)).2]
    change spec e.toRingHom q ∈ hU.fromSpec ⁻¹ᵁ V.X.basicOpen s ↔ _
    rw [hU.fromSpec_preimage_basicOpen]; rfl

end ArithmeticCore.Pipeline.FiberRealization
