/- Reading edition
Develops proper integral models of function fields, with stalk and section maps into the
field, injectivity, dominance, separatedness, and chart criteria showing points dominated
by valuation rings lie in affine charts.
-/

import P.Arithmetic.H.HypothesisBundleChainSecondHalf

noncomputable section
namespace ArithmeticCore.Pipeline.VarietyModels
open CategoryTheory AlgebraicGeometry SmoothCurveData

variable {F : Type} [Field F] (M : ProperIntegralModel F)

def copyIndex : M.X.presheaf.stalk (genericPoint M.X) ⟶ .of F := CommRingCat.ofHom M.ι

def point2 : Spec (.of F) ⟶ M.X :=
  Spec.map (copyIndex M) ≫ M.X.fromSpecStalk (genericPoint M.X)

def compare_of_coordinate_dependence (y : M.X) : M.X.presheaf.stalk y ⟶ .of F :=
  M.X.presheaf.stalkSpecializes ((genericPoint_spec M.X).specializes trivial) ≫
    copyIndex M

theorem stalkToField_apply (y : M.X) (a : M.X.presheaf.stalk y) : compare_of_coordinate_dependence M y a = M.ι (algebraMap _ _ a) := rfl

theorem spec_stalkToField_comp (y : M.X) : Spec.map (compare_of_coordinate_dependence M y) ≫ M.X.fromSpecStalk y = point2 M := by
  rw [compare_of_coordinate_dependence, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, point2]

theorem mem_local_ring_iff_exists_stalk_element {y : M.X} {x : F} : x ∈ M.CoordPolynomial y ↔ ∃ a, compare_of_coordinate_dependence M y a = x := by
  simp [ProperIntegralModel.CoordPolynomial, localRing2, ← stalkToField_apply]

theorem stalkToField_injective (y : M.X) : Function.Injective (compare_of_coordinate_dependence M y) :=
  M.ι.injective.comp (IsFractionRing.injective (M.X.presheaf.stalk y) M.X.functionField)

def ev {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Γ(M.X, U) ⟶ .of F :=
  M.X.presheaf.germ U _ h ≫ copyIndex M

theorem spec_ev_comp_fromSpec {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) :
    Spec.map (ev M h) ≫ hU.fromSpec = point2 M := by
  rw [ev, Spec.map_comp, Category.assoc, point2, ← hU.fromSpecStalk_eq_fromSpecStalk h]
  rfl

theorem image_regular_functions_eq_ev_range {U : M.X.Opens} (h : genericPoint M.X ∈ U) : M.ι '' regularFunctions U = (ev M h).hom.range := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨h, a, rfl⟩, rfl⟩

theorem ev_injective {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Function.Injective (ev M h) :=
  M.ι.injective.comp (germ_injective_of_isIntegral M.X _ h)

theorem genericMap_apply (p : Spec (.of F)) : point2 M p = genericPoint M.X := by
  rw [point2, Scheme.Hom.comp_apply]
  convert Scheme.fromSpecStalk_closedPoint (X := M.X) (x := genericPoint M.X)
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum M.X.functionField) _ _)

instance : IsDominant (point2 M) := by
  refine ⟨Dense.mono (s₁ := {genericPoint M.X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨IsLocalRing.closedPoint F, genericMap_apply M _⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec M.X).def

instance : M.X.IsSeparated := ⟨by
  rw [← Limits.terminal.comp_from M.b]
  infer_instance⟩

theorem stalk_compat_iff_comp_eq {F' : Type} [Field F'] (i : F →+* F') (M' : ProperIntegralModel F') (π : M'.X ⟶ M.X) (y : M'.X) :
    (∀ a : M.X.presheaf.stalk (π y), M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))) ↔
      point2 M' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ point2 M := by
  rw [← spec_stalkToField_comp M' y, ← spec_stalkToField_comp M (π y), Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  constructor
  · intro h
    ext a
    exact h a
  · intro h a
    exact congrArg (fun f => f.hom a) h

def HasCenter (W : ValuationSubring F) (y : M.X) : Prop := InvClosedOnUnits W (M.CoordPolynomial y : Set F)

theorem exists_valuation_with_center (y : M.X) : ∃ W, HasCenter M W y := by
  let A : LocalSubring F := .range (compare_of_coordinate_dependence M y).hom
  obtain ⟨W, hW⟩ := A.exists_le_valuationSubring
  obtain ⟨h, hl⟩ := LocalSubring.le_def.1 hW
  have e : ∀ x, x ∈ M.CoordPolynomial y ↔ x ∈ A.toSubring := fun x => by
    rw [mem_local_ring_iff_exists_stalk_element]; rfl
  refine ⟨W, fun x hx => h ((e x).1 hx), fun f hf h1 => ?_⟩
  have hu : IsUnit (Subring.inclusion h ⟨f, (e f).1 hf⟩) := (W.valuation_eq_one_iff ⟨f, h ((e f).1 hf)⟩).2 h1
  obtain ⟨u, hu⟩ := (hl.1 _ hu).exists_right_inv
  have : f * u = 1 := congrArg Subtype.val hu
  rw [← eq_inv_of_mul_eq_one_right this]
  exact (e _).2 u.2

theorem valuation_map_eq_one_of_comap {K : Type} [Field K] (W : ValuationSubring F) (i : K →+* F) {f : K}
    (h : (W.comap i).valuation f = 1) : W.valuation (i f) = 1 := by
  have hfNeZero : f ≠ 0 := fun e => by simp [e] at h
  have h1 : f ∈ W.comap i := ((W.comap i).valuation_le_one_iff f).1 h.le
  have h2 : f⁻¹ ∈ W.comap i := ((W.comap i).valuation_le_one_iff _).1 (by simp [h])
  have h3 := (W.valuation_le_one_iff _).2 h1
  have h4 := (W.valuation_le_one_iff (i f⁻¹)).2 h2
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using hfNeZero)] at h4
  exact le_antisymm h3 h4

theorem mem_affine_of_dominates {W : ValuationSubring F} {y : M.X} (h : HasCenter M W y) {U : M.X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint M.X ∈ U) (hA : M.ι '' regularFunctions U ⊆ W) : y ∈ U := by
  have d : InvClosedOnUnits (W.comap M.ι) (localRing2 y) := by
    refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun f hf h1 => ?_⟩
    obtain ⟨g, hg, e⟩ := h.2 _ ⟨f, hf, rfl⟩ (valuation_map_eq_one_of_comap W _ h1)
    rwa [M.ι.injective (e.trans (map_inv₀ _ _).symm)] at hg
  obtain ⟨h1, -, h2⟩ := regular_functions_and_affine_centres ℚ M.X M.b U hη
  have hs : regularFunctions U ⊆ W.comap M.ι := fun x hx => hA ⟨x, hx, rfl⟩
  obtain ⟨x, hx, hxUnique⟩ := (h2 hU).2 _ hs
  exact ((exists_unique_center_of_proper ℚ M.X M.b (W.comap M.ι) fun a => hs (h1 a)).unique hxUnique d) ▸ hx

theorem HasCenter.mem_hom_iff_intertwines {M : ProperIntegralModel F} {W : ValuationSubring F} {y : M.X} (h : HasCenter M W y) {U : M.X.Opens} {A : Subring F}
    (hU : M.IsAffineChart U A) (hA : A ≤ W.toSubring) : y ∈ U := mem_affine_of_dominates M h hU.1 hU.2.1 (hU.2.2.1 ▸ hA)

theorem isChart_ev_range {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) : M.IsAffineChart U (ev M h).hom.range := by
  refine ⟨hU, h, image_regular_functions_eq_ev_range M h, fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩⟩
  · have hx' : x ∈ M.ι '' regularFunctions U := by rw [image_regular_functions_eq_ev_range M h]; exact hx
    obtain ⟨g, hg, rfl⟩ := hx'
    exact ⟨g, ((regular_functions_and_affine_centres ℚ M.X M.b U h).2.1 g).1 hg y hy, rfl⟩
  · obtain ⟨W, hW⟩ := exists_valuation_with_center M y
    refine mem_affine_of_dominates M hW hU h ?_
    rw [image_regular_functions_eq_ev_range M h]
    exact fun x hx => hW.1 (hy hx)

theorem exists_bijective_of_openImmersion {X : Scheme.{0}} {B : CommRingCat.{0}} (a : Spec B ⟶ X) [IsOpenImmersion a] :
    ∃ e : Γ(X, a.opensRange) ⟶ B, Function.Bijective e ∧ Spec.map e ≫ (isAffineOpen_opensRange a).fromSpec = a := by
  let j := IsOpenImmersion.isoOfRangeEq a (isAffineOpen_opensRange a).fromSpec
    (by rw [IsAffineOpen.range_fromSpec]; rfl)
  obtain ⟨e, he⟩ := Spec.map_surjective j.hom
  have : IsIso (Spec.map e) := he ▸ inferInstance
  refine ⟨e, ?_, by rw [he]; exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  have : IsIso e := isIso_SpecMap_iff.1 this |> fun h => (ConcreteCategory.isIso_iff_bijective e).2 h
  exact ConcreteCategory.bijective_of_isIso e

theorem isChart_preimage_openImmersion {P : Scheme.{0}} (c : M.X ⟶ P) [IsClosedImmersion c] {B : CommRingCat.{0}} (a : Spec B ⟶ P)
    [IsOpenImmersion a] (φ : B ⟶ .of F) (h : Spec.map φ ≫ a = point2 M ≫ c) :
    M.IsAffineChart (c ⁻¹ᵁ a.opensRange) φ.hom.range := by
  have hV := isAffineOpen_opensRange a
  have hU : IsAffineOpen (c ⁻¹ᵁ a.opensRange) := hV.preimage c
  have hη : genericPoint M.X ∈ c ⁻¹ᵁ a.opensRange := by
    obtain ⟨p⟩ : Nonempty (Spec (.of F)) := inferInstance
    refine ⟨Spec.map φ p, ?_⟩
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, genericMap_apply]
  obtain ⟨e, he, ha⟩ := exists_bijective_of_openImmersion a
  have key : c.app a.opensRange ≫ ev M hη = e ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ha, h,
      c.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec c hV hU, ← Category.assoc, spec_ev_comp_fromSpec]
  convert isChart_ev_range M hU hη using 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := he.2 b
    exact ⟨_, congrArg (fun f => f.hom b) key⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := c.app_surjective _ hV b
    exact ⟨_, congrArg (fun f => f.hom b) key.symm⟩

theorem exists_openImmersion_of_chart {U : M.X.Opens} {A : Subring F} (h : M.IsAffineChart U A) : ∃ χ : Spec (.of A) ⟶ M.X,
    IsOpenImmersion χ ∧ Set.range χ = U ∧ Spec.map (CommRingCat.ofHom A.subtype) ≫ χ = point2 M := by
  obtain ⟨hU, hη, hA, -⟩ := h
  rw [image_regular_functions_eq_ev_range M hη] at hA
  have hA := SetLike.coe_injective hA
  subst hA
  let e : Γ(M.X, U) ≅ .of (ev M hη).hom.range := (RingEquiv.ofBijective (ev M hη).hom.rangeRestrict
    ⟨fun a b h => ev_injective M hη (congrArg Subtype.val h), (ev M hη).hom.rangeRestrict_surjective⟩).toCommRingCatIso
  refine ⟨Spec.map e.hom ≫ hU.fromSpec, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, (Spec.map e.hom).surjective.range_comp, hU.range_fromSpec]
  · rw [← Category.assoc, ← Spec.map_comp, ← spec_ev_comp_fromSpec M hU hη]
    rfl

end ArithmeticCore.Pipeline.VarietyModels
