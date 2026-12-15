/- Reading edition
Uses the polynomial description of the first chart to realize each number field element x
as the affine coordinate of a point over ℚ(x).
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma subfield_eq_top_of_mem_generator {F : Type} [Field F] [NumberField F] (x : F)
    (S : Subfield (IntermediateField.adjoin ℚ {x}))
    (hS : (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
      IntermediateField.adjoin ℚ {x}) ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨y, hy⟩ -
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hS
  | algebraMap c =>
    change algebraMap ℚ (IntermediateField.adjoin ℚ {x}) c ∈ S
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S c
  | add z w _ _ hz hw => exact S.add_mem hz hw
  | inv z _ hz => exact S.inv_mem hz
  | mul z w _ _ hz hw => exact S.mul_mem hz hw

theorem affine_point_of_chart_sections : AffinePointOfChartSections := by
  intro hPolyBound4 F _ _ x
  obtain ⟨e, he⟩ := hPolyBound4 0
  let ξ : IntermediateField.adjoin ℚ {x} :=
    ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let φ : Γ(projectiveLine, chartOpen 0) →+* IntermediateField.adjoin ℚ {x} :=
    (Polynomial.aeval ξ).toRingHom.comp e.toRingHom
  have hU : IsAffineOpen (chartOpen 0) :=
    Proj.isAffineOpen_basicOpen _ _ (X_mem_degree_one 0) one_pos
  let f : Spec (CommRingCat.of (IntermediateField.adjoin ℚ {x})) ⟶ projectiveLine :=
    Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  let pt := f (IsLocalRing.closedPoint (CommRingCat.of (IntermediateField.adjoin ℚ {x})))
  let ψ : projectiveLine.residueField pt ⟶ _ :=
    projectiveLine.descResidueField (Scheme.stalkClosedPointTo f)
  have hPoint4 : pt ∈ chartOpen 0 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h1 : projectiveLine.presheaf.germ (chartOpen 0) pt hPoint4 ≫
      projectiveLine.residue pt ≫ ψ = CommRingCat.ofHom φ := by
    rw [Scheme.residue_descResidueField]
    change projectiveLine.presheaf.germ (chartOpen 0) pt hPoint4 ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) = _
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc]
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc]
    erw [TopCat.Presheaf.germ_res_assoc, Scheme.germ_stalkClosedPointTo_Spec]
    rw [Iso.inv_hom_id_assoc]
  have key : ∀ σ, ψ.hom ((projectiveLine.residue pt).hom
      (projectiveLine.presheaf.germ (chartOpen 0) pt hPoint4 σ)) = φ σ := fun σ =>
    congrArg (fun g => CommRingCat.Hom.hom g σ) h1
  have hgen : φ (e.symm Polynomial.X) = ξ := by
    change Polynomial.aeval ξ (e (e.symm Polynomial.X)) = ξ
    rw [e.apply_symm_apply, Polynomial.aeval_X]
  have hsurj : Function.Surjective ψ.hom := by
    intro y
    have hS := subfield_eq_top_of_mem_generator x ψ.hom.fieldRange
      ⟨_, (key (e.symm Polynomial.X)).trans hgen⟩
    exact (hS ▸ Subfield.mem_top y : y ∈ ψ.hom.fieldRange)
  refine ⟨⟨pt, RingEquiv.ofBijective ψ.hom ⟨ψ.hom.injective, hsurj⟩, fun c => ?_⟩,
    projectiveLine.presheaf.germ (chartOpen 0) pt hPoint4 (e.symm Polynomial.X), ?_, ?_⟩
  · exact congrArg (fun g : ℚ →+* IntermediateField.adjoin ℚ {x} => g c)
      (Subsingleton.elim (ψ.hom.comp ((projectiveLine.residue pt).hom.comp
        ((projectiveLine.presheaf.germ ⊤ pt trivial).hom.comp projectiveLineModel.const)))
        (algebraMap ℚ _))
  · refine (he pt hPoint4).trans ?_
    change lineCoordinates (0 + 1) / lineCoordinates 0 = lineCoordinates 1
    simp [lineCoordinates]
  · exact (key _).trans hgen

end ArithmeticCore.V.SchemeSetting2
