/- Reading edition
Lifts standard smooth algebras across surjections and uses affine neighborhoods to realize
smooth morphisms locally as pullbacks along closed immersions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StandardSmoothLiftAcrossSurjection

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace SchemeGeometry

namespace LocalSmoothLifting

private theorem isPushout_postcompose_iso {C : Type w} [Category.{v} C] {Z X Y P Q : C}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} (H : IsPushout f g inl inr) (e : P ≅ Q) :
    IsPushout f g (inl ≫ e.hom) (inr ≫ e.hom) := by
  have t : IsPushout (𝟙 X) inl (inl ≫ e.hom) e.hom := IsPushout.of_horiz_isIso ⟨by simp⟩
  have h := H.paste_horiz t
  simpa using h

private theorem isPullback_spec_of_isPushout {S R B B' : CommRingCat.{u}} {f : S ⟶ R}
    {f' : S ⟶ B'} {g : R ⟶ B} {g' : B' ⟶ B} (H : IsPushout f f' g g') :
    IsPullback (Spec.map g) (Spec.map g') (Spec.map f) (Spec.map f') :=
  (H.op.map Scheme.Spec).flip

private theorem smooth_spec_of_standard_smooth {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : RingHom.IsStandardSmooth (CommRingCat.Hom.hom f)) :
    AlgebraicGeometry.Smooth (Spec.map f) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @AlgebraicGeometry.Smooth)).mpr hf.smooth

theorem exists_standard_smooth_affine_open2 {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine X] (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom ((V.ι ≫ h).appTop)) := by
  obtain ⟨_, _, V₀, hV0Affine, hyMemV0, _, _⟩ :=
    AlgebraicGeometry.Smooth.exists_isStandardSmooth h y
  have hV0LeTop : V₀ ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have hSmoothApp : RingHom.Smooth (CommRingCat.Hom.hom (h.appLE ⊤ V₀ hV0LeTop)) :=
    AlgebraicGeometry.HasRingHomProperty.appLE (@AlgebraicGeometry.Smooth) h inferInstance
      ⟨⊤, AlgebraicGeometry.isAffineOpen_top X⟩ ⟨V₀, hV0Affine⟩ hV0LeTop
  obtain ⟨s, hs, hsLocal⟩ :=
    (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
      (RingHom.smooth_iff_locally_isStandardSmooth.mp hSmoothApp)
  obtain ⟨t, htMem, hyBasic⟩ : ∃ t ∈ s, y ∈ Y.basicOpen t := by
    by_contra hcon
    push Not at hcon
    have h2 : Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y hyMemV0)) ''
          (↑s : Set ↑Γ(Y, V₀)))
        ≤ IsLocalRing.maximalIdeal ↑(Y.presheaf.stalk y) := by
      rw [Ideal.span_le]
      rintro z ⟨u, hu, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        (fun hUnitGerm => hcon u (Finset.mem_coe.mp hu) ((Y.mem_basicOpen u y hyMemV0).mpr hUnitGerm))
    have h1 : (1 : ↑(Y.presheaf.stalk y)) ∈
        Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y hyMemV0)) ''
          (↑s : Set ↑Γ(Y, V₀))) := by
      rw [← Ideal.map_span, hs, Ideal.map_top]
      exact Submodule.mem_top
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr (h2 h1))
  have hBasicLeTop : Y.basicOpen t ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have hTopLe : (⊤ : (Y.basicOpen t).toScheme.Opens) ≤ (Y.basicOpen t).ι ⁻¹ᵁ (Y.basicOpen t) := by
    simp
  have : IsLocalization.Away t ↑Γ(Y, Y.basicOpen t) := hV0Affine.isLocalization_basicOpen t
  have hStdSmooth := hsLocal t htMem ↑Γ(Y, Y.basicOpen t)
  have hA : RingHom.IsStandardSmooth
      (CommRingCat.Hom.hom (h.appLE ⊤ (Y.basicOpen t) hBasicLeTop)) := by
    have h0 : h.appLE ⊤ V₀ hV0LeTop ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op
        = h.appLE ⊤ (Y.basicOpen t) hBasicLeTop :=
      AlgebraicGeometry.Scheme.Hom.appLE_map h hV0LeTop (homOfLE (Y.basicOpen_le t)).op
    rw [← h0, CommRingCat.hom_comp]
    exact hStdSmooth
  refine ⟨Y.basicOpen t, hyBasic, hV0Affine.basicOpen t, ?_⟩
  have hfin : ((Y.basicOpen t).ι ≫ h).appTop
      = h.appLE ⊤ (Y.basicOpen t) hBasicLeTop ≫
        (Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ hTopLe := by
    rw [AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE]
    exact (AlgebraicGeometry.Scheme.Hom.appLE_eq_app ((Y.basicOpen t).ι ≫ h)).symm
  rw [hfin, CommRingCat.hom_comp]
  exact RingHom.isStandardSmooth_respectsIso.1 _
    (asIso ((Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ hTopLe)).commRingCatIsoToRingEquiv hA

theorem lift_standard_smooth_of_surjective {S R B : CommRingCat.{u}} (f : S ⟶ R)
    (hf : Function.Surjective ⇑(CommRingCat.Hom.hom f)) (g : R ⟶ B)
    (hg : RingHom.IsStandardSmooth (CommRingCat.Hom.hom g)) :
    ∃ (B' : CommRingCat.{u}) (f' : S ⟶ B') (g' : B' ⟶ B),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom f') ∧
        Function.Surjective ⇑(CommRingCat.Hom.hom g') ∧
        CategoryTheory.IsPushout f f' g g' := by
  let _ : Algebra (↑S : Type u) (↑R : Type u) := (CommRingCat.Hom.hom f).toAlgebra
  let _ : Algebra (↑R : Type u) (↑B : Type u) := (CommRingCat.Hom.hom g).toAlgebra
  let _ : Algebra (↑S : Type u) (↑B : Type u) :=
    ((CommRingCat.Hom.hom g).comp (CommRingCat.Hom.hom f)).toAlgebra
  have : IsScalarTower (↑S : Type u) (↑R : Type u) (↑B : Type u) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsStandardSmooth (↑R : Type u) (↑B : Type u) := hg
  obtain ⟨B', hBAffine, hBAux, hBExtra, hss, hCoordSpec6, e, he⟩ :=
    StandardSmoothLift.exists_standard_smooth_lift (↑S : Type u) (↑R : Type u) (↑B : Type u) hf
  have hcoe : ∀ x : (↑R : Type u) ⊗[(↑S : Type u)] B',
      (CommRingCat.Hom.hom (RingEquiv.toCommRingCatIso e.toRingEquiv).hom) x = e x :=
    fun _ => rfl
  have hAlgMapEq : ∀ r : (↑R : Type u),
      (algebraMap (↑R : Type u) (↑B : Type u)) r = (CommRingCat.Hom.hom g) r := fun _ => rfl
  have key := isPushout_postcompose_iso
    (CommRingCat.isPushout_tensorProduct (↑S : Type u) (↑R : Type u) B')
    (RingEquiv.toCommRingCatIso e.toRingEquiv)
  have e1 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      (↑R : Type u) →+* ((↑R : Type u) ⊗[(↑S : Type u)] B')) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom = g := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun r => ?_
    simpa [hcoe, hAlgMapEq] using e.commutes r
  have e2 : CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : B' →ₐ[(↑S : Type u)]
        ((↑R : Type u) ⊗[(↑S : Type u)] B')).toRingHom) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom
      = CommRingCat.ofHom hBExtra.toRingHom := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun b => ?_
    simpa [hcoe] using he b
  rw [e1, e2] at key
  exact ⟨CommRingCat.of B', CommRingCat.ofHom (algebraMap (↑S : Type u) B'),
    CommRingCat.ofHom hBExtra.toRingHom, RingHom.isStandardSmooth_algebraMap.mpr ‹_›, hCoordSpec6, key⟩

theorem exists_affine_smooth_pullback_lift {X A Y : Scheme.{u}} [AlgebraicGeometry.IsAffine X]
    [AlgebraicGeometry.IsAffine A] (i : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion i]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (A₀ : Scheme.{u})
      (_ : AlgebraicGeometry.IsAffine A₀) (f : A₀ ⟶ A) (_ : AlgebraicGeometry.Smooth f)
      (j : V.toScheme ⟶ A₀) (_ : AlgebraicGeometry.IsClosedImmersion j),
      CategoryTheory.IsPullback j (V.ι ≫ h) f i := by
  obtain ⟨V, hyV, hV, hss⟩ := exists_standard_smooth_affine_open2 h y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  obtain ⟨B', f', g', hf', hg', hpo⟩ :=
    lift_standard_smooth_of_surjective (i.appTop)
      (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine i).2
      ((V.ι ≫ h).appTop) hss
  have : AlgebraicGeometry.Smooth (Spec.map f') := smooth_spec_of_standard_smooth f' hf'
  have : AlgebraicGeometry.IsClosedImmersion (Spec.map g') :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hg'
  refine ⟨V, hyV, hV, Spec B', inferInstance, Spec.map f' ≫ A.isoSpec.inv, inferInstance,
    V.toScheme.isoSpec.hom ≫ Spec.map g', inferInstance, ?_⟩
  refine (isPullback_spec_of_isPushout hpo).flip.of_iso V.toScheme.isoSpec.symm (Iso.refl _)
    X.isoSpec.symm A.isoSpec.symm ?_ ?_ ?_ ?_
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality (V.ι ≫ h)
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality i

theorem isPullback_restrict_open {P B X A : Scheme.{u}} (pb : P ⟶ B) (projSnd3 : P ⟶ X)
    (b : B ⟶ A) (x : X ⟶ A) (H : CategoryTheory.IsPullback pb projSnd3 b x) (U : A.Opens)
    (hle : pb ⁻¹ᵁ (b ⁻¹ᵁ U) ≤ projSnd3 ⁻¹ᵁ (x ⁻¹ᵁ U)) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U))
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict projSnd3 (x ⁻¹ᵁ U))
      (AlgebraicGeometry.morphismRestrict b U)
      (AlgebraicGeometry.morphismRestrict x U) := by
  have t := _root_.AlgebraicGeometry.isPullback_morphismRestrict x U
  have s := _root_.AlgebraicGeometry.isPullback_morphismRestrict pb (b ⁻¹ᵁ U)
  have s2 := s.paste_vert H
  have p : (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U)) ≫
      (AlgebraicGeometry.morphismRestrict b U) =
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict projSnd3 (x ⁻¹ᵁ U)) ≫
        (AlgebraicGeometry.morphismRestrict x U) := by
    rw [← cancel_mono U.ι]
    simp [AlgebraicGeometry.morphismRestrict_ι, H.w]
  refine IsPullback.of_bot ?_ p t
  have e1 : (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict projSnd3 (x ⁻¹ᵁ U)) ≫ (x ⁻¹ᵁ U).ι
      = (pb ⁻¹ᵁ (b ⁻¹ᵁ U)).ι ≫ projSnd3 := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  have e2 : (AlgebraicGeometry.morphismRestrict b U) ≫ U.ι = (b ⁻¹ᵁ U).ι ≫ b :=
    AlgebraicGeometry.morphismRestrict_ι b U
  rw [e1, e2]
  exact s2

end LocalSmoothLifting

theorem exists_smooth_lift_over_basic_open :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) [AlgebraicGeometry.IsAffine X]
      (structMap : X ⟶ Spec (CommRingCat.of k)) (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
      (ambientMap : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth ambientMap]
      [AlgebraicGeometry.LocallyOfFiniteType ambientMap]
      (embedding9 : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion embedding9],
      embedding9 ≫ ambientMap = structMap →
      ∀ (Y : Scheme.{u}) (hDimY : Y ⟶ Spec (CommRingCat.of k)) (φ : Y ⟶ X)
        [AlgebraicGeometry.Smooth φ], φ ≫ structMap = hDimY → ∀ y : ↥Y,
        ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (g : Γ(A, ⊤))
          (_ : (φ ≫ embedding9).base y ∈ A.basicOpen g) (B : Scheme.{u})
          (_ : AlgebraicGeometry.IsAffine B) (pB : B ⟶ Spec (CommRingCat.of k))
          (_ : AlgebraicGeometry.Smooth pB) (_ : AlgebraicGeometry.LocallyOfFiniteType pB)
          (q : B ⟶ (A.basicOpen g).toScheme) (_ : AlgebraicGeometry.Smooth q)
          (_ : ∀ a : ↥((A.basicOpen g).toScheme), ∃ b : ↥B, q.base b = a)
          (_ : q ≫ (A.basicOpen g).ι ≫ ambientMap = pB)
          (closedEmbed : V.toScheme ⟶ B) (_ : AlgebraicGeometry.IsClosedImmersion closedEmbed)
          (ψ : V.toScheme ⟶ (embedding9 ⁻¹ᵁ A.basicOpen g).toScheme),
          ψ ≫ (embedding9 ⁻¹ᵁ A.basicOpen g).ι = V.ι ≫ φ ∧
            CategoryTheory.IsPullback closedEmbed ψ q
              (AlgebraicGeometry.morphismRestrict embedding9 (A.basicOpen g)) := by
  intro k _ X _ structMap A _ ambientMap _ _ embedding9 _ _ Y hDimY φ _ _ y
  obtain ⟨V, hyV, hV, A₀, hA₀, hA0Spec, hfA, j, hj, Hsq⟩ :=
    LocalSmoothLifting.exists_affine_smooth_pullback_lift embedding9 φ y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  have : AlgebraicGeometry.IsAffine A₀ := hA₀
  have : AlgebraicGeometry.Smooth hA0Spec := hfA
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  have hBaseEq : hA0Spec.base (j.base ⟨y, hyV⟩) = (φ ≫ embedding9).base y := by
    have hw : (j ≫ hA0Spec).base ⟨y, hyV⟩ = ((V.ι ≫ φ) ≫ embedding9).base ⟨y, hyV⟩ := by rw [Hsq.w]
    exact hw
  have hmem : (φ ≫ embedding9).base y ∈ Set.range hA0Spec.base := ⟨j.base ⟨y, hyV⟩, hBaseEq⟩
  obtain ⟨pushforwardImage, ⟨hImageMem, ⟨g, rfl⟩, rfl⟩, hpU, hImageSub⟩ :=
    (AlgebraicGeometry.isBasis_basicOpen A).exists_subset_of_mem_open hmem
      hA0Spec.isOpenMap.isOpen_range
  have hle : j ⁻¹ᵁ (hA0Spec ⁻¹ᵁ A.basicOpen g) ≤ (V.ι ≫ φ) ⁻¹ᵁ (embedding9 ⁻¹ᵁ A.basicOpen g) := by
    have hPreimageEq : (j ≫ hA0Spec) ⁻¹ᵁ A.basicOpen g = ((V.ι ≫ φ) ≫ embedding9) ⁻¹ᵁ A.basicOpen g := by
      rw [Hsq.w]
    exact le_of_eq hPreimageEq
  have hSquare4 := LocalSmoothLifting.isPullback_restrict_open j (V.ι ≫ φ) hA0Spec embedding9 Hsq
    (A.basicOpen g) hle
  have hPreimageAffine : AlgebraicGeometry.IsAffineOpen (hA0Spec ⁻¹ᵁ A.basicOpen g) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top A₀).basicOpen _
  have : AlgebraicGeometry.IsAffine (hA0Spec ⁻¹ᵁ A.basicOpen g).toScheme := hPreimageAffine
  have hPreimageAffineJ : AlgebraicGeometry.IsAffineOpen (j ⁻¹ᵁ (hA0Spec ⁻¹ᵁ A.basicOpen g)) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen, AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top V.toScheme).basicOpen _
  have : AlgebraicGeometry.IsAffine (j ⁻¹ᵁ (hA0Spec ⁻¹ᵁ A.basicOpen g)).toScheme := hPreimageAffineJ
  set W : V.toScheme.Opens := j ⁻¹ᵁ (hA0Spec ⁻¹ᵁ A.basicOpen g)
  have hrange : Set.range (W.ι ≫ V.ι).base = Set.range ((W.ι ≫ V.ι).opensRange).ι.base := by
    simp
  obtain ⟨e, hIsoSpec⟩ : ∃ e : W.toScheme ≅ ((W.ι ≫ V.ι).opensRange).toScheme,
      e.hom ≫ ((W.ι ≫ V.ι).opensRange).ι = W.ι ≫ V.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (W.ι ≫ V.ι) _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h1 : e.inv ≫ (W.ι ≫ V.ι) = ((W.ι ≫ V.ι).opensRange).ι := by
    rw [Iso.inv_comp_eq]
    exact hIsoSpec.symm
  have hRangeAffine : AlgebraicGeometry.IsAffineOpen ((W.ι ≫ V.ι).opensRange) :=
    AlgebraicGeometry.isAffineOpen_opensRange (W.ι ≫ V.ι)
  have hyRange : y ∈ (W.ι ≫ V.ι).opensRange := by
    show y ∈ Set.range (W.ι ≫ V.ι).base
    refine ⟨⟨⟨y, hyV⟩, ?_⟩, rfl⟩
    show hA0Spec.base (j.base ⟨y, hyV⟩) ∈ A.basicOpen g
    rw [hBaseEq]
    exact hpU
  have hLiftPoint2 : ∀ a : ↥((A.basicOpen g).toScheme),
      ∃ b : ↥((hA0Spec ⁻¹ᵁ A.basicOpen g).toScheme),
        (AlgebraicGeometry.morphismRestrict hA0Spec (A.basicOpen g)).base b = a := by
    intro a
    obtain ⟨x, hx⟩ := hImageSub a.2
    have hxPreimage : x ∈ hA0Spec ⁻¹ᵁ A.basicOpen g := by
      show hA0Spec.base x ∈ A.basicOpen g
      rw [hx]
      exact a.2
    refine ⟨⟨x, hxPreimage⟩, Subtype.ext ?_⟩
    have hb := AlgebraicGeometry.morphismRestrict_base_coe hA0Spec (A.basicOpen g)
      (⟨x, hxPreimage⟩ : ↥(hA0Spec ⁻¹ᵁ A.basicOpen g))
    exact hb.trans hx
  have hψ' : V.toScheme.homOfLE hle ≫
      (AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (embedding9 ⁻¹ᵁ A.basicOpen g) ≫
        (embedding9 ⁻¹ᵁ A.basicOpen g).ι) = W.ι ≫ V.ι ≫ φ := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  refine ⟨(W.ι ≫ V.ι).opensRange, hyRange, hRangeAffine, g, hpU, (hA0Spec ⁻¹ᵁ A.basicOpen g).toScheme,
    inferInstance,
    (AlgebraicGeometry.morphismRestrict hA0Spec (A.basicOpen g)) ≫ (A.basicOpen g).ι ≫ ambientMap,
    inferInstance, inferInstance,
    AlgebraicGeometry.morphismRestrict hA0Spec (A.basicOpen g), inferInstance, hLiftPoint2, rfl,
    e.inv ≫ AlgebraicGeometry.morphismRestrict j (hA0Spec ⁻¹ᵁ A.basicOpen g), inferInstance,
    e.inv ≫ (V.toScheme.homOfLE hle ≫
      AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (embedding9 ⁻¹ᵁ A.basicOpen g)), ?_, ?_⟩
  · rw [← h1]
    simp only [Category.assoc]
    rw [hψ']
  · refine hSquare4.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp

end SchemeGeometry

end
