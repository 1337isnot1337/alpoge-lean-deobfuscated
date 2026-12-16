/- Reading edition
For an abelian variety over a number field, show that the underlying scheme
is Noetherian with countably many opens and a countable function field. Use
these facts to factor generic complex points through the generic stalk.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FieldOfDefinitionStatement

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety2 K)

theorem countable_numberField : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

theorem countable_sections_of_affine {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    Countable Γ(A.toOver.left, W) := by
  have := countable_numberField (K := K)
  have k := A.toOver.hom.finiteType_appLE (isAffineOpen_top _) hW le_top
  have : Countable Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective.countable
  let _ := (A.toOver.hom.appLE ⊤ W le_top).hom.toAlgebra
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
  have : Countable (MvPolynomial (Fin n) Γ(Spec (.of K), ⊤)) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
  exact hp.countable

theorem isNoetherianRing_sections_of_affine {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    IsNoetherianRing Γ(A.toOver.left, W) := by
  have : IsNoetherianRing Γ(Spec (.of K), ⊤) :=
    isNoetherianRing_of_ringEquiv K (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm
  let _ := (A.toOver.hom.appLE ⊤ W le_top).hom.toAlgebra
  have : Algebra.FiniteType Γ(Spec (.of K), ⊤) Γ(A.toOver.left, W) :=
    A.toOver.hom.finiteType_appLE (isAffineOpen_top _) hW le_top
  exact Algebra.FiniteType.isNoetherianRing Γ(Spec (.of K), ⊤) Γ(A.toOver.left, W)

theorem isNoetherian_variety : IsNoetherian A.toOver.left :=
  { toIsLocallyNoetherian := ⟨fun U => isNoetherianRing_sections_of_affine A U.2⟩
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom }

theorem countable_opens : Countable A.toOver.left.Opens := by
  set X := A.toOver.left
  have := isNoetherian_variety A
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => (V : Set X))
    (fun V => V.1.isOpen) fun x _ => by
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hxV⟩
  have : ∀ V : t, Countable Γ(X, V.1.1) := fun V => countable_sections_of_affine A V.1.2
  let b : (Σ V : t, Γ(X, V.1.1)) → Set X := fun j => X.basicOpen j.2
  have hb : IsTopologicalBasis (Set.range b) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hxU hU => ?_
    · rintro _ ⟨j, rfl⟩
      exact (X.basicOpen j.2).isOpen
    · obtain ⟨V, hV, hxV⟩ : ∃ V ∈ t, x ∈ (V : Set X) := by simpa using ht (Set.mem_univ x)
      obtain ⟨f, hfU, hxf⟩ := V.2.exists_basicOpen_le (V := ⟨U, hU⟩) ⟨x, hxU⟩ hxV
      exact ⟨_, ⟨⟨⟨V, hV⟩, f⟩, rfl⟩, hxf, hfU⟩
  refine Function.Surjective.countable
    (f := fun s : Finset (Σ V : t, Γ(X, V.1.1)) =>
      (⟨⋃ j ∈ s, b j, isOpen_biUnion fun j _ => (X.basicOpen j.2).isOpen⟩ : X.Opens)) fun U => ?_
  obtain ⟨s, hs, e⟩ := (isCompact_open_iff_eq_finite_iUnion_of_isTopologicalBasis b hb
    (fun _ => NoetherianSpace.isCompact _) U).1 ⟨NoetherianSpace.isCompact _, U.isOpen⟩
  exact ⟨hs.toFinset, Opens.ext (by simp [e])⟩

theorem countable_functionField : Countable A.functionField2 := by
  set X := A.toOver.left
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X W hW
  have := countable_sections_of_affine A hW
  exact (IsLocalization.mk'_surjective (nonZeroDivisors Γ(X, W))
    (S := X.functionField)).countable

theorem eq_genericPoint_of_mem_all_opens {X : Scheme} [IrreducibleSpace X] {y : X}
    (h : ∀ O : X.Opens, Nonempty O → y ∈ O) : y = genericPoint X := by
  have : Dense ({y} : Set X) := dense_iff_inter_open.2 fun U hU ⟨z, hz⟩ =>
    ⟨y, h ⟨U, hU⟩ ⟨⟨z, hz⟩⟩, rfl⟩
  exact ((genericPoint_spec X).eq (by simpa [IsGenericPoint] using this.closure_eq)).symm

theorem is_local_hom_to_complex {F : Type} [Field F] (f : F →+* ℂ) : IsLocalHom f :=
  ⟨fun a ha => isUnit_iff_ne_zero.2 fun h => by simp [h] at ha⟩

end FieldOfDefinitionStatement

open FieldOfDefinitionStatement in
public theorem dual_main_theorem : DualStatement := by
  intro K _ _ A i
  refine ⟨countable_opens A, countable_functionField A, fun P hP => ?_⟩
  set X := A.toOver.left
  set Q := (Additive.toMul P).left with hQ
  obtain ⟨φ, hφ, hPhiSpec⟩ : ∃ (φ : X.presheaf.stalk (genericPoint X) ⟶ CommRingCat.of ℂ),
      IsLocalHom φ.hom ∧ Q = Spec.map φ ≫ X.fromSpecStalk (genericPoint X) := by
    have e := (SpecToEquivOfLocalRing X (CommRingCat.of ℂ)).symm_apply_apply Q
    generalize hs : SpecToEquivOfLocalRing X (CommRingCat.of ℂ) Q = s at e
    obtain ⟨y, φ, hφ⟩ := s
    have hy : y = genericPoint X := by
      have : Q (IsLocalRing.closedPoint (CommRingCat.of ℂ)) = y := by
        simpa using congrArg Sigma.fst hs
      rw [← this]
      exact eq_genericPoint_of_mem_all_opens fun O hO => hP O hO (Set.mem_univ _)
    subst hy
    exact ⟨φ, hφ, by simpa using e.symm⟩
  refine ⟨φ.hom, ?_, fun σ h => ?_⟩
  · have w := congrArg (fun f => f.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
      (Over.w (Additive.toMul P))
    simp only [← hQ, hPhiSpec, AbelianVariety2.specOver2, Over.mk_hom, Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.fromSpecStalk_appTop, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id, Category.id_comp] at w
    have w' : (Scheme.ΓSpecIso (.of K)).inv ≫ A.toOver.hom.appTop ≫
        X.presheaf.germ ⊤ (genericPoint X) trivial ≫ φ = CommRingCat.ofHom i := by
      rw [w, Iso.inv_hom_id_assoc]
    exact congrArg CommRingCat.Hom.hom w'
  · have e1 : A.pointsMap2 σ h P = P ↔ Spec.map (CommRingCat.ofHom σ) ≫ Q = Q := by
      constructor
      · intro e
        exact congrArg (fun R => (Additive.toMul R).left) e
      · intro e
        exact Additive.toMul.injective (Over.OverMorphism.ext e)
    have hσ : IsLocalHom (φ ≫ CommRingCat.ofHom σ).hom := is_local_hom_to_complex _
    rw [e1, hPhiSpec, ← Category.assoc, ← Spec.map_comp]
    constructor
    · intro e
      have := (SpecToEquivOfLocalRing X (CommRingCat.of ℂ)).symm.injective
        (a₁ := ⟨genericPoint X, φ ≫ CommRingCat.ofHom σ, hσ⟩) (a₂ := ⟨genericPoint X, φ, hφ⟩) e
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at this
      simpa using congrArg CommRingCat.Hom.hom this
    · intro e
      rw [show φ ≫ CommRingCat.ofHom σ = φ from CommRingCat.hom_ext (by simpa using e)]
