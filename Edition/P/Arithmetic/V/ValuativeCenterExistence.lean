/- Reading edition
Proves that any valuation ring of the function field containing the constants has a center
on the proper variety, using an equidistant center lemma derived from properness.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory ArithmeticCore.V.SchemeSetting2

namespace ValuativeCenterExists

private theorem exists_valuative_center_of_proper (k : Type) [Field k] (Z : Scheme.{0})
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsIntegral Z] [IsProper g]
    (O : ValuationSubring Z.functionField)
    (hO : ∀ a : k, ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop ≫
      Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom a ∈ O) :
    ∃ x : Z, ∀ (U : Z.Opens) (_ : x ∈ U), haveI : Nonempty U := ⟨⟨x, ‹_›⟩⟩
      ∀ b : Γ(Z, U), Z.germToFunctionField U b ∈ O := by
  let ι : k →+* O := (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop ≫
      Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom).codRestrict O.toSubring hO
  let i₂ : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom ι)
  let i₁ : Spec (CommRingCat.of Z.functionField) ⟶ Z := Z.fromSpecStalk (genericPoint Z)
  have hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))) g i₂ := by
    constructor
    apply ext_of_isAffine
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of k)).inv]
    simp only [i₁, i₂, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, ← Spec.map_comp]
    rw [← Scheme.ΓSpecIso_inv_naturality]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have hex : ValuativeCriterion.Existence g := by
    have h : UniversallyClosed g := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let S : ValuativeCommSq g := ⟨O, Z.functionField, i₁, i₂, hsq⟩
  let lift := (hex S).exists_lift.some
  let l : Spec (CommRingCat.of O) ⟶ Z := lift.l
  have hl : Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField)) ≫ l = i₁ := lift.fac_left
  refine ⟨l.base (IsLocalRing.closedPoint O), fun U hU => ?_⟩
  have htop : (⊤ : (Spec (CommRingCat.of O)).Opens) ≤ l ⁻¹ᵁ U := fun p _ =>
    ((IsLocalRing.specializes_closedPoint p).map l.base.hom.continuous).mem_open U.isOpen hU
  have hη : genericPoint Z ∈ U :=
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr ⟨_, Set.mem_univ _, hU⟩
  have key : l.appLE U ⊤ htop ≫ (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appTop
      = Z.presheaf.germ U (genericPoint Z) hη ≫
        (Scheme.ΓSpecIso (CommRingCat.of Z.functionField)).inv := by
    have hm : ∀ (m : Spec (CommRingCat.of Z.functionField) ⟶ Z) (hm : m = i₁) (e),
        m.appLE U ⊤ e = i₁.appLE U ⊤ (hm ▸ e) := by
      rintro m rfl e
      rfl
    have hle : (⊤ : (Spec (CommRingCat.of Z.functionField)).Opens) ≤
        Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField)) ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have hA : (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appLE ⊤ ⊤ hle =
        (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appTop := by
      change (Spec.map _).app ⊤ ≫ (Spec _).presheaf.map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← hA, Scheme.Hom.appLE_comp_appLE, hm _ hl]
    simp only [i₁, Scheme.Hom.appLE, Scheme.fromSpecStalk_app hη, Category.assoc]
    change _ ≫ _ ≫ (Spec _).presheaf.map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have key₂ : l.appLE U ⊤ htop ≫ (Scheme.ΓSpecIso (CommRingCat.of O)).hom ≫
      CommRingCat.ofHom (algebraMap O Z.functionField) = Z.presheaf.germ U (genericPoint Z) hη := by
    have := key =≫ (Scheme.ΓSpecIso (CommRingCat.of Z.functionField)).hom
    simpa only [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id,
      Category.comp_id] using this
  intro b
  have := congrArg (fun f => f.hom b) key₂
  simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at this
  rw [← this]
  exact SetLike.coe_mem _

end ValuativeCenterExists

open ValuativeCenterExists in
theorem valuative_center_exists : ValuativeCenterExists := by
  intro k _ V O hO
  have hAlgMap : ∀ a : k, ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop ≫
      V.X.presheaf.germ ⊤ (genericPoint V.X) trivial).hom a ∈ O := fun a => by
    have := hO a
    rwa [V.algebraMap_eq] at this
  obtain ⟨x, hx⟩ := exists_valuative_center_of_proper k V.X V.toBase O hAlgMap
  refine ⟨x, fun f ⟨a, ha⟩ => ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := V.X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨x, hU⟩⟩
  rw [← ha, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hU s]
  exact hx U hU s

end ArithmeticCore.Complete2
