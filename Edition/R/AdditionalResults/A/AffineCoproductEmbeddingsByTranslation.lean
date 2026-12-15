/- Reading edition
Uses distinct extra coordinate values and Lagrange interpolation to embed finite
coproducts of affine schemes as closed subschemes and extend local smooth coordinate
descriptions by one equation.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.S.SmoothLocalEquationTransport
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.S.SmoothLocalEquationsUnderZeroExtension
import R.AdditionalResults.A.AffineSpaceCoordinateProducts
import R.AdditionalResults.A.AffineReindexingAndOneCoordinateExtension
import R.AdditionalResults.A.AffineCoordinateBlockClosedImmersions
import R.AdditionalResults.B.BasicOpenReciprocalEmbedding
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.S.SchemeCoproductClosedImmersions
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def fieldToGlobalSections {X : Scheme.{u}} (k : Type u) [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) : k →+* ↑(X.presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp (Scheme.Hom.appTop p).hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

private theorem exists_extraCoord_translation (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : extendedAffineSpace k M ⟶ extendedAffineSpace k M,
      f ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
        (∀ b : Fin M, pullbackCoord f (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (extraCoord k M) =
          extraCoord k M +
            fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a := by
  refine ⟨AffineSpace.homOfVector (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k))
              (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
          (fun j : Fin 1 =>
            AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) +
              fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a)
          i.down),
    ?_, ?_, ?_⟩
  · simp
  · intro b
    simp [pullbackCoord_eq]
  · simp

def extraCoordTranslation (k : Type u) [Field k] (M : ℕ) (a : k) : extendedAffineSpace k M ⟶ extendedAffineSpace k M :=
  (exists_extraCoord_translation k M a).choose

@[simp]
theorem extraCoordTranslation_projection (k : Type u) [Field k] (M : ℕ) (a : k) :
    extraCoordTranslation k M a ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_extraCoord_translation k M a).choose_spec.1

theorem extraCoordTranslation_projection_assoc2 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    extraCoordTranslation k M a ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g := by
  rw [← Category.assoc, extraCoordTranslation_projection]

theorem extraCoordTranslation_left_coord (k : Type u) [Field k] (M : ℕ) (a : k) (b : Fin M) :
    pullbackCoord (extraCoordTranslation k M a) (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_extraCoord_translation k M a).choose_spec.2.1 b

theorem extraCoordTranslation_extraCoord (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (extraCoordTranslation k M a))) (extraCoord k M) =
      extraCoord k M +
        fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a :=
  (exists_extraCoord_translation k M a).choose_spec.2.2

private theorem fieldToGlobalSections_apply (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    fieldToGlobalSections k p a =
      (ConcreteCategory.hom (Scheme.Hom.appTop p))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv) a) :=
  rfl

private theorem appTop_fieldToGlobalSections (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k)) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop f)) (fieldToGlobalSections k p a) =
      fieldToGlobalSections k (f ≫ p) a := by
  rw [fieldToGlobalSections_apply, fieldToGlobalSections_apply, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

private theorem fieldToGlobalSections_neg (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    fieldToGlobalSections k p (-a) = -fieldToGlobalSections k p a :=
  map_neg (fieldToGlobalSections k p) a

theorem extraCoordTranslation_comp_neg (k : Type u) [Field k] (M : ℕ) (a : k) :
    extraCoordTranslation k M a ≫ extraCoordTranslation k M (-a) = 𝟙 (extendedAffineSpace k M) := by
  have hBasePoint : ∀ b : k,
      extraCoordTranslation k M b ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := extraCoordTranslation_projection k M
  have hconst : ∀ b c : k,
      (ConcreteCategory.hom (Scheme.Hom.appTop (extraCoordTranslation k M b)))
          (fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c) =
        fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c := by
    intro b c
    rw [appTop_fieldToGlobalSections, hBasePoint b]
  have H0 : (extraCoordTranslation k M a ≫ extraCoordTranslation k M (-a)) ≫
      affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (extendedAffineSpace k M) ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, hBasePoint, hBasePoint, Category.id_comp]
  have H : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (extraCoordTranslation k M a ≫ extraCoordTranslation k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (extendedAffineSpace k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    rintro ⟨b | j⟩
    · have h1 := extraCoordTranslation_left_coord k M a b
      have h2 := extraCoordTranslation_left_coord k M (-a) b
      rw [pullbackCoord_eq] at h1 h2
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h1, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    · have h1 := extraCoordTranslation_extraCoord k M a
      have h2 := extraCoordTranslation_extraCoord k M (-a)
      rw [← extra_coord_eq_inr k M j, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2,
        map_add, h1, hconst, map_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply,
        add_neg_cancel_right]
  apply AffineSpace.hom_ext
  · exact H0
  · exact H

theorem neg_comp_extraCoordTranslation (k : Type u) [Field k] (M : ℕ) (a : k) :
    extraCoordTranslation k M (-a) ≫ extraCoordTranslation k M a = 𝟙 (extendedAffineSpace k M) := by
  have h1 : (extraCoordTranslation k M (-a) ≫ extraCoordTranslation k M a) ≫
      affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (extendedAffineSpace k M) ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, extraCoordTranslation_projection, extraCoordTranslation_projection, Category.id_comp]
  have h2 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (extraCoordTranslation k M (-a) ≫ extraCoordTranslation k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (extendedAffineSpace k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    obtain ⟨i⟩ := i
    cases i with
    | inl b =>
      have hg : (ConcreteCategory.hom (Scheme.Hom.appTop (extraCoordTranslation k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := extraCoordTranslation_left_coord k M a b
        rwa [pullbackCoord_eq] at h
      have hf : (ConcreteCategory.hom (Scheme.Hom.appTop (extraCoordTranslation k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := extraCoordTranslation_left_coord k M (-a) b
        rwa [pullbackCoord_eq] at h
      rw [hg, hf]
    | inr j =>
      rw [← extra_coord_eq_inr k M j, extraCoordTranslation_extraCoord, map_add,
        extraCoordTranslation_extraCoord, appTop_fieldToGlobalSections, extraCoordTranslation_projection,
        fieldToGlobalSections_neg]
      ring
  exact AffineSpace.hom_ext h1 h2

def extraCoordTranslationIso (k : Type u) [Field k] (M : ℕ) (a : k) : extendedAffineSpace k M ≅ extendedAffineSpace k M where
  hom := extraCoordTranslation k M a
  inv := extraCoordTranslation k M (-a)
  hom_inv_id := extraCoordTranslation_comp_neg k M a
  inv_hom_id := neg_comp_extraCoordTranslation k M a

@[simp]
theorem extraCoordTranslationIso_hom (k : Type u) [Field k] (M : ℕ) (a : k) :
    (extraCoordTranslationIso k M a).hom = extraCoordTranslation k M a := rfl

@[simp]
theorem extraCoordTranslationIso_inv (k : Type u) [Field k] (M : ℕ) (a : k) :
    (extraCoordTranslationIso k M a).inv = extraCoordTranslation k M (-a) := rfl

private theorem exists_constantCoord_inclusion (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : affineSpaceOverField k (ULift.{u, 0} (Fin M)) ⟶ extendedAffineSpace k M,
      f ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          affineSpaceProjection k (ULift.{u, 0} (Fin M)) ∧
        IsClosedImmersion f ∧
        f ≫ affineSumLeftProjection k M 1 = 𝟙 (affineSpaceOverField k (ULift.{u, 0} (Fin M))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (extraCoord k M) =
          fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M))) a := by
  refine ⟨AffineSpace.homOfVector (affineSpaceProjection k (ULift.{u, 0} (Fin M)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))
          (fun _ : Fin 1 =>
            fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M))) a)
          i.down),
    ?_, ?_, ?_, ?_⟩
  · simp
  · refine closed_immersion_of_coord_lifts _ ?_ ?_
    · simp
    · rintro ⟨b⟩
      exact ⟨AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)), by simp⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, left_projection_comp_structure]
      simp
    · rintro ⟨b⟩
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, left_projection_app_top_coord]
      simp
  · simp

def constantCoordInclusion (k : Type u) [Field k] (M : ℕ) (a : k) :
    affineSpaceOverField k (ULift.{u, 0} (Fin M)) ⟶ extendedAffineSpace k M :=
  (exists_constantCoord_inclusion k M a).choose

@[simp]
theorem constantCoordInclusion_projection (k : Type u) [Field k] (M : ℕ) (a : k) :
    constantCoordInclusion k M a ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      affineSpaceProjection k (ULift.{u, 0} (Fin M)) :=
  (exists_constantCoord_inclusion k M a).choose_spec.1

theorem constantCoordInclusion_proj_assoc (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    constantCoordInclusion k M a ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      affineSpaceProjection k (ULift.{u, 0} (Fin M)) ≫ g := by
  rw [← Category.assoc, constantCoordInclusion_projection]

theorem isClosedImmersion_constantCoord (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (constantCoordInclusion k M a) :=
  (exists_constantCoord_inclusion k M a).choose_spec.2.1

instance instClosedImmersionConstantCoord (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (constantCoordInclusion k M a) :=
  isClosedImmersion_constantCoord k M a

@[simp]
theorem constantCoordInclusion_leftProjection (k : Type u) [Field k] (M : ℕ) (a : k) :
    constantCoordInclusion k M a ≫ affineSumLeftProjection k M 1 = 𝟙 (affineSpaceOverField k (ULift.{u, 0} (Fin M))) :=
  (exists_constantCoord_inclusion k M a).choose_spec.2.2.1

@[simp]
theorem constantCoordInclusion_leftProj_assoc (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : affineSpaceOverField k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    constantCoordInclusion k M a ≫ affineSumLeftProjection k M 1 ≫ g = g := by
  rw [← Category.assoc, constantCoordInclusion_leftProjection, Category.id_comp]

theorem constantCoordInclusion_extraCoord (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (constantCoordInclusion k M a))) (extraCoord k M) =
      fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M))) a :=
  (exists_constantCoord_inclusion k M a).choose_spec.2.2.2

def sliceSeparator (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : ↑((extendedAffineSpace k M).presheaf.obj (Opposite.op ⊤)) :=
  ∏ j ∈ Finset.univ.erase i,
    (extraCoord k M -
      fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e j))

def sliceSeparatingOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : (extendedAffineSpace k M).Opens :=
  (extendedAffineSpace k M).basicOpen (sliceSeparator k M e i)

abbrev sliceMap (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) {A : ι → Scheme.{u}}
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) : A i ⟶ extendedAffineSpace k M :=
  ρ i ≫ constantCoordInclusion k M (e i)

def coproductSliceMap (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) : (∐ A) ⟶ extendedAffineSpace k M :=
  Sigma.desc fun i => ρ i ≫ constantCoordInclusion k M (e i)

@[simp]
theorem coproduct_slice_comm (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) :
    Sigma.ι A i ≫ coproductSliceMap k M e A ρ = ρ i ≫ constantCoordInclusion k M (e i) := by
  simp [coproductSliceMap]

@[simp]
theorem coproduct_slice_comm_assoc2 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι)
    {Z : Scheme.{u}} (g : extendedAffineSpace k M ⟶ Z) :
    Sigma.ι A i ≫ coproductSliceMap k M e A ρ ≫ g = ρ i ≫ constantCoordInclusion k M (e i) ≫ g := by
  rw [← Category.assoc, coproduct_slice_comm, Category.assoc]

private theorem constantCoord_extendedSection (k : Type u) [Field k] (M : ℕ) (a : k)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (constantCoordInclusion k M a))) (extendedSection k M G) = G := by
  have hp : extendedSection k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (affineSumLeftProjection k M 1))) G := rfl
  rw [hp, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, constantCoordInclusion_leftProjection,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem constantCoord_fieldToGlobalSections (k : Type u) [Field k] (M : ℕ) (a x : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (constantCoordInclusion k M a)))
        (fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) x) =
      fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M))) x := by
  rw [appTop_fieldToGlobalSections, constantCoordInclusion_projection]

private def lagrangeSection (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (j : ι) : ↑((extendedAffineSpace k M).presheaf.obj (Opposite.op ⊤)) :=
  fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
    ∏ l ∈ Finset.univ.erase j,
      (extraCoord k M -
        fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l))

private theorem constantCoord_lagrangeSection (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (constantCoordInclusion k M (e i))))
        (lagrangeSection k M e j) = if j = i then 1 else 0 := by
  have hEvalEq : lagrangeSection k M e j =
      fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
          ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
        ∏ l ∈ Finset.univ.erase j,
          (extraCoord k M -
            fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
              (e l)) := rfl
  rw [hEvalEq, map_mul, map_prod]
  simp only [map_sub, constantCoord_fieldToGlobalSections, constantCoordInclusion_extraCoord]
  have hProdEq : (∏ l ∈ Finset.univ.erase j,
        (fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M))) (e i) -
          fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M))) (e l))) =
      fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase j, (e i - e l)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (map_sub _ _ _).symm
  rw [hProdEq, ← map_mul]
  by_cases hji : j = i
  · rw [if_pos hji, ← hji]
    have hNonzero : (∏ l ∈ Finset.univ.erase j, (e j - e l)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
    rw [inv_mul_cancel₀ hNonzero, map_one]
  · have hz : (∏ l ∈ Finset.univ.erase j, (e i - e l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun hc => hji hc.symm, Finset.mem_univ i⟩)
        (sub_self (e i))
    rw [if_neg hji, hz, mul_zero, map_zero]

private theorem constantCoord_interpolation_sum (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (G : ι → ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) (i : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (constantCoordInclusion k M (e i))))
        (∑ j : ι, extendedSection k M (G j) * lagrangeSection k M e j) = G i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [map_mul, constantCoord_extendedSection,
      constantCoord_lagrangeSection k M e he i i]
    simp
  · intro j _ hj
    simp only [map_mul, constantCoord_lagrangeSection k M e he i j]
    rw [if_neg hj, mul_zero]

private theorem coproduct_globalSections_ext (k : Type u) [Field k] {ι : Type u} (A : ι → Scheme.{u})
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (s t : ↑((∐ A).presheaf.obj (Opposite.op ⊤)))
    (h : ∀ i : ι, (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) s =
      (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) t) : s = t := by
  have hCoprodProp : ∀ (v : ↑((∐ A).presheaf.obj (Opposite.op ⊤))) (c : ULift.{u, 0} (Fin 1)),
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => v))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) c) = v := by
    intro v c
    simp
  have hfg : AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s) =
      AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t) := by
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro c
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [hCoprodProp s c, hCoprodProp t c]
      exact h i
  calc s = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) :=
        (hCoprodProp s ⟨0⟩).symm
    _ = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) := by
        rw [hfg]
    _ = t := hCoprodProp t ⟨0⟩

theorem isClosedImmersion_coproductSliceMap (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    [∀ i, IsAffine (A i)] (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)))
    [∀ i, IsClosedImmersion (ρ i)] : IsClosedImmersion (coproductSliceMap k M e A ρ) := by
  have hCoprodAffine : IsAffine (∐ A) := inferInstance
  have hsurj : ∀ F : ↑((∐ A).presheaf.obj (Opposite.op ⊤)),
      ∃ H : ↑((extendedAffineSpace k M).presheaf.obj (Opposite.op ⊤)),
        (ConcreteCategory.hom (Scheme.Hom.appTop (coproductSliceMap k M e A ρ))) H = F := by
    intro F
    refine ⟨∑ j : ι, extendedSection k M (ambientSectionLift k M (ρ j)
        ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) *
          lagrangeSection k M e j, ?_⟩
    refine coproduct_globalSections_ext k A
      (Sigma.desc fun j => ρ j ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M))) _ _ fun i => ?_
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, coproduct_slice_comm, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,
      constantCoord_interpolation_sum k M e he
        (fun j => ambientSectionLift k M (ρ j)
          ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) i,
      pullback_ambient_section_lift]
  exact IsClosedImmersion.of_surjective_of_isAffine (coproductSliceMap k M e A ρ) hsurj

theorem coproductSliceMap_projection (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M))) :
    coproductSliceMap k M e A ρ ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = q := by
  refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun i => ?_
  rw [coproduct_slice_comm_assoc2, constantCoordInclusion_projection, hq i]

private theorem exists_sigma_inclusion_preimage {ι : Type u} (A : ι → Scheme.{u}) (x : ↥(∐ A)) :
    ∃ (j : ι) (b : ↥(A j)), (Sigma.ι A j).base b = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk A).surjective x
  exact ⟨i, y, (sigmaMk_mk A i y).symm⟩

private theorem coproductSliceMap_base_inclusion (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (j : ι)
    (b : ↥(A j)) :
    (coproductSliceMap k M e A ρ).base ((Sigma.ι A j).base b) =
      (ρ j ≫ constantCoordInclusion k M (e j)).base b := by
  show (Sigma.ι A j ≫ coproductSliceMap k M e A ρ).base b = (ρ j ≫ constantCoordInclusion k M (e j)).base b
  rw [coproduct_slice_comm]

private theorem constantCoord_sliceSeparator (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (constantCoordInclusion k M (e j)))) (sliceSeparator k M e i) =
      fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have hLagrangeEq : sliceSeparator k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (extraCoord k M -
          fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [hLagrangeEq, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, constantCoordInclusion_extraCoord, appTop_fieldToGlobalSections,
    constantCoordInclusion_projection]

private theorem sliceMap_sliceSeparator (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (ρ j ≫ constantCoordInclusion k M (e j))))
        (sliceSeparator k M e i) =
      fieldToGlobalSections k (ρ j ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, constantCoord_sliceSeparator,
    appTop_fieldToGlobalSections]

private theorem sliceMap_mem_separatingOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) (b : ↥(A i)) :
    (ρ i ≫ constantCoordInclusion k M (e i)).base b ∈ sliceSeparatingOpen k M e i := by
  have hProdNe : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.2 fun hx => (Finset.mem_erase.1 hl).1 (he hx).symm
  have hunit : IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (ρ i ≫ constantCoordInclusion k M (e i))))
      (sliceSeparator k M e i)) := by
    rw [sliceMap_sliceSeparator]
    exact IsUnit.map _ (isUnit_iff_ne_zero.2 hProdNe)
  have hRestriction3 : (Opens.map (ρ i ≫ constantCoordInclusion k M (e i)).base).obj (sliceSeparatingOpen k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ i ≫ constantCoordInclusion k M (e i)))) (sliceSeparator k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ i ≫ constantCoordInclusion k M (e i)).base).obj (sliceSeparatingOpen k M e i) = ⊤ := by
    rw [hRestriction3]
    exact (A i).basicOpen_of_isUnit hunit
  have hmem : b ∈ (Opens.map (ρ i ≫ constantCoordInclusion k M (e i)).base).obj (sliceSeparatingOpen k M e i) := by
    rw [hpre]; trivial
  exact hmem

private theorem sliceMap_notMem_other_separatingOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i j : ι) (hNonzero : j ≠ i)
    (b : ↥(A j)) :
    (ρ j ≫ constantCoordInclusion k M (e j)).base b ∉ sliceSeparatingOpen k M e i := by
  have hResidualZero : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hNonzero, Finset.mem_univ j⟩) (sub_self _)
  have hRestriction3 : (Opens.map (ρ j ≫ constantCoordInclusion k M (e j)).base).obj (sliceSeparatingOpen k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ j ≫ constantCoordInclusion k M (e j)))) (sliceSeparator k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ j ≫ constantCoordInclusion k M (e j)).base).obj (sliceSeparatingOpen k M e i) = ⊥ := by
    rw [hRestriction3, sliceMap_sliceSeparator, hResidualZero, map_zero, Scheme.basicOpen_zero]
  intro hmem
  have hbMem : b ∈ (Opens.map (ρ j ≫ constantCoordInclusion k M (e j)).base).obj (sliceSeparatingOpen k M e i) :=
    hmem
  rw [hpre] at hbMem
  simp at hbMem

private theorem quasiCompact_coproductSliceMap (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)] :
    QuasiCompact (coproductSliceMap k M e A ρ) := by
  have hCompQuasiCompact4 : ∀ j, QuasiCompact (ρ j ≫ constantCoordInclusion k M (e j)) := fun j => inferInstance
  refine ⟨fun V hV1 hV2 => ?_⟩
  have hPreimageUnion : ⇑(coproductSliceMap k M e A ρ).base ⁻¹' V =
      ⋃ j, ⇑(Sigma.ι A j).base '' (⇑(ρ j ≫ constantCoordInclusion k M (e j)).base ⁻¹' V) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨j, b, rfl⟩ := exists_sigma_inclusion_preimage A y
      refine Set.mem_iUnion.2 ⟨j, b, ?_, rfl⟩
      show (ρ j ≫ constantCoordInclusion k M (e j)).base b ∈ V
      rw [← coproductSliceMap_base_inclusion k M e A ρ j b]
      exact hy
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨b, hb, rfl⟩ := hj
      show (coproductSliceMap k M e A ρ).base ((Sigma.ι A j).base b) ∈ V
      rw [coproductSliceMap_base_inclusion]
      exact hb
  rw [hPreimageUnion]
  refine isCompact_iUnion fun j => ?_
  exact (QuasiCompact.isCompact_preimage (f := ρ j ≫ constantCoordInclusion k M (e j)) V hV1 hV2).image
    (Sigma.ι A j).continuous

private theorem coproductSliceMap_ker_on_slice (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (i : ι) (U : (extendedAffineSpace k M).Opens) (hU : U ≤ sliceSeparatingOpen k M e i) :
    (Scheme.Hom.ker (coproductSliceMap k M e A ρ)).comap U.ι =
      (Scheme.Hom.ker (ρ i ≫ constantCoordInclusion k M (e i))).comap U.ι := by
  have : QuasiCompact (coproductSliceMap k M e A ρ) := quasiCompact_coproductSliceMap k M e A ρ
  have : QuasiCompact (ρ i ≫ constantCoordInclusion k M (e i)) := inferInstance
  have hFunEq10 : ⇑(Scheme.Opens.ι (X := A i)
        ((Opens.map (ρ i ≫ constantCoordInclusion k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
      ⇑(Sigma.ι A i).base ∘
        ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ constantCoordInclusion k M (e i)).base).obj U)).base :=
    funext fun _ => rfl
  have hrange :
      Set.range ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ constantCoordInclusion k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
        Set.range ⇑(Scheme.Opens.ι (X := ∐ A)
          ((Opens.map (coproductSliceMap k M e A ρ).base).obj U)).base := by
    rw [hFunEq10, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    show ⇑(Sigma.ι A i).base '' (⇑(ρ i ≫ constantCoordInclusion k M (e i)).base ⁻¹'
        (U : Set ↥(extendedAffineSpace k M))) =
      ⇑(coproductSliceMap k M e A ρ).base ⁻¹' (U : Set ↥(extendedAffineSpace k M))
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      show (coproductSliceMap k M e A ρ).base ((Sigma.ι A i).base b) ∈ (U : Set ↥(extendedAffineSpace k M))
      rw [coproductSliceMap_base_inclusion]
      exact hb
    · intro y hy
      obtain ⟨j, b, rfl⟩ := exists_sigma_inclusion_preimage A y
      have hb : (ρ j ≫ constantCoordInclusion k M (e j)).base b ∈ (U : Set ↥(extendedAffineSpace k M)) := by
        have hy' : (coproductSliceMap k M e A ρ).base ((Sigma.ι A j).base b) ∈
            (U : Set ↥(extendedAffineSpace k M)) := hy
        rwa [coproductSliceMap_base_inclusion] at hy'
      rcases eq_or_ne j i with rfl | hNonzero
      · exact ⟨b, hb, rfl⟩
      · exact absurd (hU hb) (sliceMap_notMem_other_separatingOpen k M e A ρ i j hNonzero b)
  refine (comap_ker_eq_ker_of_restrict_iso (coproductSliceMap k M e A ρ) U
      ((ρ i ≫ constantCoordInclusion k M (e i)) ∣_ U)
      (IsOpenImmersion.isoOfRangeEq _ _ hrange).hom ?_).trans
    (comap_ker_eq_restrict_ker (ρ i ≫ constantCoordInclusion k M (e i)) U).symm
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, coproduct_slice_comm, morphismRestrict_ι]

private theorem constantCoord_eq_inclusion_translate (k : Type u) [Field k] (M : ℕ) (a : k) :
    constantCoordInclusion k M a = leftBlockInclusion k M 1 ≫ extraCoordTranslation k M a := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, extraCoordTranslation_projection, left_block_inclusion_over_base, constantCoordInclusion_projection]
  · rintro ⟨b | j⟩
    · have h0 := constantCoordInclusion_leftProjection k M a
      have h1 := congrArg
        (fun m : affineSpaceOverField k (ULift.{u, 0} (Fin M)) ⟶
            affineSpaceOverField k (ULift.{u, 0} (Fin M)) =>
          (ConcreteCategory.hom (Scheme.Hom.appTop m))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))) h0
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, left_projection_app_top_coord,
        Scheme.Hom.id_appTop, CommRingCat.id_apply] at h1
      rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2 := extraCoordTranslation_left_coord k M a b
      rw [pullbackCoord_eq] at h2
      rw [h2]
      have h3 := pullback_coord_left_block_inl k M 1 b
      rw [pullbackCoord_eq] at h3
      rw [h3]
    · rw [← extra_coord_eq_inr k M j, constantCoordInclusion_extraCoord, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, extraCoordTranslation_extraCoord, map_add, appTop_fieldToGlobalSections,
        left_block_inclusion_over_base]
      have h4 := pullback_coord_left_block_inr k M 1 (0 : Fin 1)
      rw [pullbackCoord_eq] at h4
      rw [extra_coord_eq_inr_zero, h4, zero_add]

private theorem smooth_coordinates_constantCoord (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u)
    [Field k] (M c : ℕ) (a : k) {B : Scheme.{u}}
    (σ : B ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion σ]
    (hσ : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M))) σ c) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ constantCoordInclusion k M a) (c + 1) := by
  have h1 : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ leftBlockInclusion k M 1) (c + 1) := HasSmoothLocalEquations.comp_left_block_inclusion2 hSmooth31 k σ 1 hσ
  have h2 := h1.postcomp_iso (extraCoordTranslationIso k M a)
      (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (by simp)
  rw [constantCoord_eq_inclusion_translate, ← Category.assoc]
  exact h2

theorem smooth_coordinates_coproductSliceMap (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (coproductSliceMap k M e A ρ) (c + 1) := by
  rw [has_smooth_local_equations_iff]
  intro x
  obtain ⟨i, a, rfl⟩ := exists_sigma_inclusion_preimage A x
  have hModel := smooth_coordinates_constantCoord hSmooth31 k M c (e i) (ρ i) (h i)
  rw [has_smooth_local_equations_iff] at hModel
  obtain ⟨W, hW, q, hqSmooth, hqAux10, hqSpec5⟩ := hModel a
  have : Smooth q := hqSmooth
  refine ⟨W ⊓ sliceSeparatingOpen k M e i, ?_,
    (extendedAffineSpace k M).homOfLE (inf_le_left) ≫ q, inferInstance, ?_, ?_⟩
  · show (coproductSliceMap k M e A ρ).base ((Sigma.ι A i).base a) ∈ W ⊓ sliceSeparatingOpen k M e i
    rw [coproductSliceMap_base_inclusion]
    exact ⟨hW, sliceMap_mem_separatingOpen k M e he A ρ i a⟩
  · rw [Category.assoc, hqAux10, ← Category.assoc, Scheme.homOfLE_ι]
  · have hInfRestrict := coproductSliceMap_ker_on_slice k M e A ρ i (W ⊓ sliceSeparatingOpen k M e i)
      inf_le_right
    rw [Scheme.IdealSheafData.comap_comp, ← hqSpec5, restrict_ideal_eq_comap, restrict_ideal_eq_comap,
      ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    exact hInfRestrict

def coproductSliceOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)))
    (i : ι) : (∐ A).Opens :=
  (Opens.map (coproductSliceMap k M e A ρ).base).obj (sliceSeparatingOpen k M e i)

private theorem sigma_inclusion_pullback_separator (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j ≫ coproductSliceMap k M e A ρ)))
        (sliceSeparator k M e i) =
      fieldToGlobalSections k (ρ j ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have hFunEq10 : sliceSeparator k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (extraCoord k M -
          fieldToGlobalSections k (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [coproduct_slice_comm, hFunEq10, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
    constantCoordInclusion_extraCoord, appTop_fieldToGlobalSections, appTop_fieldToGlobalSections,
    appTop_fieldToGlobalSections, constantCoordInclusion_projection]

private theorem preimage_own_separatingOpen_eq_top (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) :
    (Opens.map (Sigma.ι A i ≫ coproductSliceMap k M e A ρ).base).obj (sliceSeparatingOpen k M e i) = ⊤ := by
  have hpre : (Opens.map (Sigma.ι A i ≫ coproductSliceMap k M e A ρ).base).obj (sliceSeparatingOpen k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A i ≫ coproductSliceMap k M e A ρ))) (sliceSeparator k M e i)) :=
    Scheme.preimage_basicOpen _ _
  rw [hpre, sigma_inclusion_pullback_separator k M e A ρ i i]
  have hNonzero : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
  apply Scheme.basicOpen_of_isUnit
  exact IsUnit.map (fieldToGlobalSections k (ρ i ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M))))
    (isUnit_iff_ne_zero.mpr hNonzero)

private theorem preimage_other_separatingOpen_eq_bot (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i j : ι) (hij : j ≠ i) :
    (Opens.map (Sigma.ι A j ≫ coproductSliceMap k M e A ρ).base).obj (sliceSeparatingOpen k M e i) = ⊥ := by
  have hpre : (Opens.map (Sigma.ι A j ≫ coproductSliceMap k M e A ρ).base).obj (sliceSeparatingOpen k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A j ≫ coproductSliceMap k M e A ρ))) (sliceSeparator k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hResidualZero : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (sub_self (e j))
  rw [hpre, sigma_inclusion_pullback_separator k M e A ρ i j, hResidualZero, map_zero]
  simp

private theorem range_inclusion_eq_range_sliceOpen (k : Type u) [Field k] (M : ℕ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) :
    Set.range (Sigma.ι A i).base = Set.range (coproductSliceOpen k M e A ρ i).ι.base := by
  rw [Scheme.Opens.range_ι]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ (Opens.map (Sigma.ι A i ≫ coproductSliceMap k M e A ρ).base).obj
        (sliceSeparatingOpen k M e i) := by
      rw [preimage_own_separatingOpen_eq_top k M e he A ρ i]
      simp
    exact hy
  · intro x hx
    obtain ⟨j, y, rfl⟩ := exists_sigma_inclusion_preimage A x
    by_cases hij : j = i
    · subst hij
      exact Set.mem_range_self y
    · exfalso
      have hy : y ∈ (Opens.map (Sigma.ι A j ≫ coproductSliceMap k M e A ρ).base).obj
          (sliceSeparatingOpen k M e i) := hx
      rw [preimage_other_separatingOpen_eq_bot k M e A ρ i j hij] at hy
      have hy' : y ∈ ((⊥ : (A j).Opens) : Set ↥(A j)) := hy
      rw [TopologicalSpace.Opens.coe_bot] at hy'
      exact (Set.mem_empty_iff_false y).mp hy'

private theorem exists_coproductSliceOpen_iso (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) :
    ∃ φ : A i ≅ (↑(coproductSliceOpen k M e A ρ i) : Scheme.{u}),
      φ.hom ≫ (coproductSliceOpen k M e A ρ i).ι = Sigma.ι A i := by
  have hrange := range_inclusion_eq_range_sliceOpen k M e he A ρ i
  refine ⟨IsOpenImmersion.isoOfRangeEq (Sigma.ι A i) (coproductSliceOpen k M e A ρ i).ι hrange, ?_⟩
  apply IsOpenImmersion.isoOfRangeEq_hom_fac

def coproductSliceOpenIso (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) :
    A i ≅ (↑(coproductSliceOpen k M e A ρ i) : Scheme.{u}) :=
  (exists_coproductSliceOpen_iso k M e he A ρ i).choose

@[simp]
theorem coproductSliceOpenIso_hom_inclusion (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) :
    (coproductSliceOpenIso k M e he A ρ i).hom ≫ (coproductSliceOpen k M e A ρ i).ι = Sigma.ι A i :=
  (exists_coproductSliceOpen_iso k M e he A ρ i).choose_spec

@[simp]
theorem sliceOpenIso_hom_inclusion_assoc (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) (i : ι) {Z : Scheme.{u}}
    (g : (∐ A) ⟶ Z) :
    (coproductSliceOpenIso k M e he A ρ i).hom ≫ (coproductSliceOpen k M e A ρ i).ι ≫ g =
      Sigma.ι A i ≫ g := by
  rw [← Category.assoc, coproductSliceOpenIso_hom_inclusion]

abbrev reindexedCoproductSliceMap (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) :
    (∐ A) ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin (M + 1))) :=
  coproductSliceMap k M e A ρ ≫
    (affineSpaceReindexIso (liftedFinSumEquiv.{u} M 1) (Spec (CommRingCat.of k))).hom

theorem reindexedCoproductSliceMap_projection (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M))) :
    reindexedCoproductSliceMap k M e A ρ ≫ affineSpaceProjection k (ULift.{u, 0} (Fin (M + 1))) = q := by
  rw [Category.assoc, reindex_iso_hom_comp_field_projection]
  exact coproductSliceMap_projection k M e A ρ q hq

theorem smooth_coordinates_reindexed_slices (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (M + 1))))
      (reindexedCoproductSliceMap k M e A ρ) (c + 1) := by
  have : IsClosedImmersion (coproductSliceMap k M e A ρ) := isClosedImmersion_coproductSliceMap k M e he A ρ
  exact (smooth_coordinates_coproductSliceMap hSmooth31 k M c e he A ρ h).postcomp_iso
    (affineSpaceReindexIso (liftedFinSumEquiv.{u} M 1) (Spec (CommRingCat.of k)))
    (affineSpaceProjection k (ULift.{u, 0} (Fin (M + 1))))
    (reindex_iso_hom_comp_field_projection k (liftedFinSumEquiv.{u} M 1))

end SchemeGeometry

end
