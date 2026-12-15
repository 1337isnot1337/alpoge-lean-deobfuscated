/- Reading edition
Constructs a closed embedding of a basic open into affine space by adjoining a reciprocal
coordinate and extends the local smooth coordinate description by one equation.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.S.SmoothLocalEquationTransport
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineOriginAndBlockInclusionIdeals
import R.AdditionalResults.S.SmoothLocalEquationsUnderZeroExtension
import R.AdditionalResults.A.AffineSpaceCoordinateProducts
import R.AdditionalResults.A.AffineReindexingAndOneCoordinateExtension
import R.AdditionalResults.A.AffineCoordinateBlockClosedImmersions
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

abbrev extendedAffineSpace (k : Type u) [Field k] (M : ℕ) : Scheme.{u} :=
  affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin 1))

def extraCoord (k : Type u) [Field k] (M : ℕ) :
    ↑((extendedAffineSpace k M).presheaf.obj (Opposite.op ⊤)) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))

@[simp]
theorem extra_coord_eq_inr_zero (k : Type u) [Field k] (M : ℕ) :
    extraCoord k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  rfl

theorem extra_coord_eq_inr (k : Type u) [Field k] (M : ℕ) (j : Fin 1) :
    extraCoord k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

theorem extra_coord_pullback_left_block_zero (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (f : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ leftBlockInclusion k M 1))) (extraCoord k M) = 0 := by
  have h1 := pullback_coord_left_block_inr k M 1 (0 : Fin 1)
  rw [pullbackCoord_eq] at h1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, extra_coord_eq_inr_zero, h1, map_zero]

def extendedSection (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((extendedAffineSpace k M).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (affineSumLeftProjection k M 1))) G

def extendedBasicOpen (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (extendedAffineSpace k M).Opens :=
  (extendedAffineSpace k M).basicOpen (extendedSection k M G)

private theorem is_unit_on_basic_open {X : Scheme.{u}}
    (f : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) := by
  have h1 : (↑(X.basicOpen f) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) =
      (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f := (Scheme.preimage_basicOpen ..).symm
  have h2 : (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  have hbo := h1.trans h2
  refine RingedSpace.isUnit_of_isUnit_germ
    ((↑(X.basicOpen f) : Scheme.{u}).toLocallyRingedSpace.toRingedSpace) ⊤ _ ?_
  intro x hx
  refine ((↑(X.basicOpen f) : Scheme.{u}).mem_basicOpen
    ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) x hx).mp ?_
  rw [hbo]
  exact Opens.mem_top _

theorem extended_section_is_unit_on_open (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extendedSection k M G)) :=
  is_unit_on_basic_open (extendedSection k M G)

def extendedSectionUnit (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))ˣ :=
  (extended_section_is_unit_on_open k M G).unit

@[simp]
theorem extended_section_unit_val (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (extendedSectionUnit k M G).val =
      (ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extendedSection k M G) :=
  IsUnit.unit_spec _

private theorem pullback_coord_left_projection (k : Type u) [Field k] (M : ℕ) {T : Scheme.{u}}
    (t : T ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (j : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (t ≫ affineSumLeftProjection k M 1)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨j⟩ : ULift.{u, 0} (Fin M))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop t))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, left_projection_app_top_coord]

private theorem exists_extra_coord_substitution (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ f : (↑(extendedBasicOpen k M G) : Scheme.{u}) ⟶ extendedAffineSpace k M,
      f ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          (extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
      (∀ a : Fin M,
          pullbackCoord f ⟨Sum.inl a⟩ = pullbackCoord (extendedBasicOpen k M G).ι ⟨Sum.inl a⟩) ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (extraCoord k M) = s ∧
      f ≫ affineSumLeftProjection k M 1 = (extendedBasicOpen k M G).ι ≫ affineSumLeftProjection k M 1 := by
  obtain ⟨f, hfImmersion, hfComp⟩ :
      ∃ f : (↑(extendedBasicOpen k M G) : Scheme.{u}) ⟶ extendedAffineSpace k M,
        f ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
            (extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
          ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
            (ConcreteCategory.hom (Scheme.Hom.appTop f))
                (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
              Sum.elim
                (fun a : Fin M =>
                  pullbackCoord (extendedBasicOpen k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
                (fun _ : Fin 1 => s) i.down := by
    refine ⟨AffineSpace.homOfVector
        ((extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
        (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
          Sum.elim
            (fun a : Fin M =>
              pullbackCoord (extendedBasicOpen k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
            (fun _ : Fin 1 => s) i.down), ?_, ?_⟩
    · apply AffineSpace.homOfVector_over
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
  refine ⟨f, hfImmersion, ?_, ?_, ?_⟩
  · intro a
    exact (pullbackCoord_eq f (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
      (hfComp (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
  · exact hfComp (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
  · refine AffineSpace.hom_ext ?_ ?_
    · have h1 : (f ≫ affineSumLeftProjection k M 1) ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M)) =
          ((extendedBasicOpen k M G).ι ≫ affineSumLeftProjection k M 1) ≫
            affineSpaceProjection k (ULift.{u, 0} (Fin M)) := by
        rw [Category.assoc, Category.assoc, left_projection_comp_structure, hfImmersion]
      exact h1
    · intro i
      obtain ⟨j⟩ := i
      exact (pullback_coord_left_projection k M f j).trans
        ((hfComp (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
          ((pullbackCoord_eq (extendedBasicOpen k M G).ι
              (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
            (pullback_coord_left_projection k M (extendedBasicOpen k M G).ι j).symm))

def extraCoordSubstitution (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(extendedBasicOpen k M G) : Scheme.{u}) ⟶ extendedAffineSpace k M :=
  (exists_extra_coord_substitution k M G s).choose

theorem extra_coord_substitution_over_base (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    extraCoordSubstitution k M G s ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_extra_coord_substitution k M G s).choose_spec.1

theorem extra_coord_substitution_left_coord (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) (a : Fin M) :
    pullbackCoord (extraCoordSubstitution k M G s) ⟨Sum.inl a⟩ =
      pullbackCoord (extendedBasicOpen k M G).ι ⟨Sum.inl a⟩ :=
  (exists_extra_coord_substitution k M G s).choose_spec.2.1 a

theorem extra_coord_substitution_extra_coord (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (extraCoordSubstitution k M G s))) (extraCoord k M) = s :=
  (exists_extra_coord_substitution k M G s).choose_spec.2.2.1

@[simp]
theorem extra_coord_substitution_left_proj (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    extraCoordSubstitution k M G s ≫ affineSumLeftProjection k M 1 = (extendedBasicOpen k M G).ι ≫ affineSumLeftProjection k M 1 :=
  (exists_extra_coord_substitution k M G s).choose_spec.2.2.2

@[simp]
theorem extra_coord_substitution_left_proj_assoc2 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : affineSpaceOverField k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    extraCoordSubstitution k M G s ≫ affineSumLeftProjection k M 1 ≫ g = (extendedBasicOpen k M G).ι ≫ affineSumLeftProjection k M 1 ≫ g := by
  rw [← Category.assoc, extra_coord_substitution_left_proj, Category.assoc]

private theorem mem_extended_basic_open_iff (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (y : ↥(extendedAffineSpace k M)) :
    y ∈ extendedBasicOpen k M G ↔
      (affineSumLeftProjection k M 1).base y ∈ (affineSpaceOverField k (ULift.{u, 0} (Fin M))).basicOpen G :=
  Iff.symm (iff_of_eq (congrArg (fun U : (extendedAffineSpace k M).Opens => y ∈ U)
    (Scheme.preimage_basicOpen (affineSumLeftProjection k M 1) G)))

private theorem exists_substitution_on_open (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ g : (↑(extendedBasicOpen k M G) : Scheme.{u}) ⟶ (↑(extendedBasicOpen k M G) : Scheme.{u}),
      g ≫ (extendedBasicOpen k M G).ι = extraCoordSubstitution k M G s := by
  have hrange : Set.range (extraCoordSubstitution k M G s).base ⊆
      Set.range (extendedBasicOpen k M G).ι.base := by
    rintro _ ⟨x, rfl⟩
    have h1 : (affineSumLeftProjection k M 1).base ((extraCoordSubstitution k M G s).base x) =
        (affineSumLeftProjection k M 1).base ((extendedBasicOpen k M G).ι.base x) :=
      congrArg (fun f : (↑(extendedBasicOpen k M G) : Scheme.{u}) ⟶
          affineSpaceOverField k (ULift.{u, 0} (Fin M)) => f.base x)
        (extra_coord_substitution_left_proj k M G s)
    have hx : (extendedBasicOpen k M G).ι.base x ∈ extendedBasicOpen k M G := by
      have h0 : (extendedBasicOpen k M G).ι.base x ∈ Set.range (extendedBasicOpen k M G).ι.base :=
        Set.mem_range_self x
      rw [Scheme.Opens.range_ι] at h0
      exact h0
    have h2 := (mem_extended_basic_open_iff k M G ((extendedBasicOpen k M G).ι.base x)).1 hx
    rw [Scheme.Opens.range_ι]
    refine (mem_extended_basic_open_iff k M G ((extraCoordSubstitution k M G s).base x)).2 ?_
    rw [h1]
    exact h2
  exact ⟨IsOpenImmersion.lift (extendedBasicOpen k M G).ι (extraCoordSubstitution k M G s) hrange,
    IsOpenImmersion.lift_fac (extendedBasicOpen k M G).ι (extraCoordSubstitution k M G s) hrange⟩

def substitutionOnOpen (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(extendedBasicOpen k M G) : Scheme.{u}) ⟶ (↑(extendedBasicOpen k M G) : Scheme.{u}) :=
  (exists_substitution_on_open k M G s).choose

@[simp]
theorem substitution_on_open_comp_inclusion (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    substitutionOnOpen k M G s ≫ (extendedBasicOpen k M G).ι = extraCoordSubstitution k M G s :=
  (exists_substitution_on_open k M G s).choose_spec

@[simp]
theorem substitution_on_open_inclusion_assoc (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : extendedAffineSpace k M ⟶ Z) :
    substitutionOnOpen k M G s ≫ (extendedBasicOpen k M G).ι ≫ g = extraCoordSubstitution k M G s ≫ g := by
  rw [← Category.assoc, substitution_on_open_comp_inclusion]

private theorem app_top_surjective_closed_immersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsClosedImmersion f] :
    Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine ..).2

private theorem exists_ambient_section_lift (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) G = F :=
  app_top_surjective_closed_immersion ρ F

def ambientSectionLift (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)) :=
  (exists_ambient_section_lift k M ρ F).choose

@[simp]
theorem pullback_ambient_section_lift (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) (ambientSectionLift k M ρ F) = F :=
  (exists_ambient_section_lift k M ρ F).choose_spec

abbrev zeroExtendedEmbedding (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] :
    A ⟶ extendedAffineSpace k M :=
  ρ ≫ leftBlockInclusion k M 1

private theorem extended_section_eq_pullback (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    extendedSection k M G = (ConcreteCategory.hom (Scheme.Hom.appTop (affineSumLeftProjection k M 1))) G :=
  rfl

private theorem substitution_pullback_extended_section (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (extraCoordSubstitution k M G s))) (extendedSection k M G) =
      (ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extendedSection k M G) := by
  rw [extended_section_eq_pullback, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, extra_coord_substitution_left_proj]

private theorem substitution_fixes_section_unit (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (substitutionOnOpen k M G s))) ((extendedSectionUnit k M G).val) =
      (extendedSectionUnit k M G).val := by
  rw [extended_section_unit_val, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, substitution_on_open_comp_inclusion,
    substitution_pullback_extended_section]

private theorem substitution_fixes_inverse_unit (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (substitutionOnOpen k M G s))) (((extendedSectionUnit k M G)⁻¹).val) =
      ((extendedSectionUnit k M G)⁻¹).val := by
  have h1 : (ConcreteCategory.hom (Scheme.Hom.appTop (substitutionOnOpen k M G s)))
      (((extendedSectionUnit k M G)⁻¹).val) * (extendedSectionUnit k M G).val = 1 := by
    rw [← substitution_fixes_section_unit k M G s, ← map_mul, Units.inv_mul, map_one]
  exact (Units.inv_eq_of_mul_eq_one_left h1).symm

private theorem substitution_comp_eq_id_of_pullback (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s t : ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))
    (ht : (ConcreteCategory.hom (Scheme.Hom.appTop (substitutionOnOpen k M G s))) t =
      (ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extraCoord k M)) :
    substitutionOnOpen k M G s ≫ substitutionOnOpen k M G t = 𝟙 _ := by
  rw [← cancel_mono (extendedBasicOpen k M G).ι, Category.assoc, substitution_on_open_comp_inclusion, Category.id_comp]
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (substitutionOnOpen k M G s ≫ extraCoordSubstitution k M G t) ≫
        affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, extra_coord_substitution_over_base, ← Category.assoc, substitution_on_open_comp_inclusion,
        extra_coord_substitution_over_base]
    exact h1
  · intro i
    obtain ⟨j⟩ := i
    cases j with
    | inl a =>
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← pullbackCoord_eq (extraCoordSubstitution k M G t)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        extra_coord_substitution_left_coord,
        pullbackCoord_eq (extendedBasicOpen k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, substitution_on_open_comp_inclusion,
        ← pullbackCoord_eq (extraCoordSubstitution k M G s)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        extra_coord_substitution_left_coord,
        pullbackCoord_eq (extendedBasicOpen k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))]
    | inr b =>
      rw [← extra_coord_eq_inr k M b, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        extra_coord_substitution_extra_coord, ht]

private theorem is_iso_add_reciprocal_substitution (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (substitutionOnOpen k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extraCoord k M) +
        ((extendedSectionUnit k M G)⁻¹).val)) := by
  refine ⟨⟨substitutionOnOpen k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extraCoord k M) -
        ((extendedSectionUnit k M G)⁻¹).val), ?_, ?_⟩⟩
  · apply substitution_comp_eq_id_of_pullback
    rw [map_sub, substitution_fixes_inverse_unit, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, substitution_on_open_comp_inclusion, extra_coord_substitution_extra_coord]
    ring
  · apply substitution_comp_eq_id_of_pullback
    rw [map_add, substitution_fixes_inverse_unit, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, substitution_on_open_comp_inclusion, extra_coord_substitution_extra_coord]
    ring

private theorem exists_reciprocal_embedding_preimage (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ leftBlockInclusion k M 1).base).obj (extendedBasicOpen k M G)) :
    ∃ e : (↑V : Scheme.{u}) ⟶ (↑(extendedBasicOpen k M G) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (extendedBasicOpen k M G).ι ≫ affineSumLeftProjection k M 1 = V.ι ≫ ρ ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (extendedBasicOpen k M G).ι)))
          (extraCoord k M * extendedSection k M G) = 1 := by
  subst hV
  have hci : IsClosedImmersion ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G) := by
    have hClosedImm : IsClosedImmersion (ρ ≫ leftBlockInclusion k M 1) := inferInstance
    infer_instance
  have hiso := is_iso_add_reciprocal_substitution k M G
  refine ⟨((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G) ≫
      substitutionOnOpen k M G ((ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι))
        (extraCoord k M) + ((extendedSectionUnit k M G)⁻¹).val), ?_, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hci
  · rw [Category.assoc, substitution_on_open_inclusion_assoc, extra_coord_substitution_left_proj, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, leftBlockInclusion_leftProjection,
      Category.comp_id]
  · have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop
        ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extraCoord k M)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι,
        ← Category.assoc]
      exact extra_coord_pullback_left_block_zero k M _
    rw [Category.assoc, substitution_on_open_comp_inclusion, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul,
      extra_coord_substitution_extra_coord, substitution_pullback_extended_section, ← extended_section_unit_val, map_mul,
      map_add, h0, zero_add, ← map_mul, Units.inv_mul, map_one]

private theorem exists_basic_open_reciprocal_embedding (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ e : (↑(A.basicOpen F) : Scheme.{u}) ⟶
        (↑(extendedBasicOpen k M (ambientSectionLift k M ρ F)) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι ≫ affineSumLeftProjection k M 1 = (A.basicOpen F).ι ≫ ρ ∧
      (ConcreteCategory.hom
          (Scheme.Hom.appTop (e ≫ (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι)))
          (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F)) = 1 := by
  refine exists_reciprocal_embedding_preimage k M ρ (ambientSectionLift k M ρ F) (A.basicOpen F) ?_
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ leftBlockInclusion k M 1)))
      (extendedSection k M (ambientSectionLift k M ρ F)) = F := by
    rw [extended_section_eq_pullback, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      leftBlockInclusion_leftProjection, Category.comp_id, pullback_ambient_section_lift]
  exact (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
    (Scheme.preimage_basicOpen (ρ ≫ leftBlockInclusion k M 1)
      (extendedSection k M (ambientSectionLift k M ρ F))).symm

def reciprocalEmbeddingOnOpen (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ (↑(extendedBasicOpen k M (ambientSectionLift k M ρ F)) : Scheme.{u}) :=
  (exists_basic_open_reciprocal_embedding k M ρ F).choose

theorem reciprocal_embedding_on_open_closed (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (reciprocalEmbeddingOnOpen k M ρ F) :=
  (exists_basic_open_reciprocal_embedding k M ρ F).choose_spec.1

instance instClosedImmersionReciprocalOnOpen (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (reciprocalEmbeddingOnOpen k M ρ F) :=
  reciprocal_embedding_on_open_closed k M ρ F

theorem reciprocal_embedding_on_open_proj (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    reciprocalEmbeddingOnOpen k M ρ F ≫ (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι ≫ affineSumLeftProjection k M 1 =
      (A.basicOpen F).ι ≫ ρ :=
  (exists_basic_open_reciprocal_embedding k M ρ F).choose_spec.2.1

def basicOpenReciprocalEmbedding (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ extendedAffineSpace k M :=
  reciprocalEmbeddingOnOpen k M ρ F ≫ (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι

theorem reciprocal_embedding_product_eq_one (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (basicOpenReciprocalEmbedding k M ρ F)))
        (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F)) = 1 :=
  (exists_basic_open_reciprocal_embedding k M ρ F).choose_spec.2.2

private theorem is_unit_of_mul_sub_one_nonunit {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (a b : R) (h : ¬ IsUnit (φ (a * b - 1))) : IsUnit (φ b) := by
  rw [map_sub, map_mul, map_one] at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ a * φ b) with h1 | h1
  · exact isUnit_of_mul_isUnit_right h1
  · refine absurd ?_ h
    have h2 := h1.neg
    rwa [neg_sub] at h2

private theorem false_of_is_unit_map_zero {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (h : IsUnit (φ (0 : R))) : False := by
  rw [map_zero] at h
  exact not_isUnit_zero h

private theorem is_closed_image_in_closed_subset {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : Y → X) (hg : Topology.IsInducing g) (S : Set X) (C : Set Y)
    (hSC : S = g '' C) (hC : IsClosed C) (W : Set X) (hW : IsClosed W) (h1 : S ⊆ W)
    (h2 : W ⊆ Set.range g) :
    IsClosed S := by
  obtain ⟨D, hD, hPreimage⟩ := hg.isClosed_iff.1 hC
  have hImageEq : g '' C = D ∩ Set.range g := by
    rw [← hPreimage, Set.image_preimage_eq_inter_range]
  have hSEq : S = D ∩ W := by
    refine Set.Subset.antisymm (Set.subset_inter ?_ h1) ?_
    · rw [hSC, hImageEq]
      exact fun x hx => hx.1
    · intro x hx
      rw [hSC, hImageEq]
      exact ⟨hx.1, h2 hx.2⟩
  rw [hSEq]
  exact hD.inter hW

theorem basic_open_reciprocal_embedding_closed (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basicOpenReciprocalEmbedding k M ρ F) := by
  have hpre : IsPreimmersion (basicOpenReciprocalEmbedding k M ρ F) := by
    show IsPreimmersion (reciprocalEmbeddingOnOpen k M ρ F ≫ (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι)
    infer_instance
  have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop (basicOpenReciprocalEmbedding k M ρ F)))
      (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F) - 1) = 0 := by
    rw [map_sub, map_one, reciprocal_embedding_product_eq_one, sub_self]
  have hind : Topology.IsInducing (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι.base :=
    (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι.isOpenEmbedding.toIsEmbedding.toIsInducing
  have hC : IsClosed (Set.range (reciprocalEmbeddingOnOpen k M ρ F).base) :=
    (Scheme.Hom.isClosedEmbedding (reciprocalEmbeddingOnOpen k M ρ F)).isClosed_range
  have heq : Set.range (basicOpenReciprocalEmbedding k M ρ F).base =
      (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι.base '' Set.range (reciprocalEmbeddingOnOpen k M ρ F).base := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(reciprocalEmbeddingOnOpen k M ρ F).base y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hW : IsClosed ((((extendedAffineSpace k M).basicOpen
      (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F) - 1) : (extendedAffineSpace k M).Opens) :
        Set ↥(extendedAffineSpace k M))ᶜ) :=
    ((extendedAffineSpace k M).basicOpen
      (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F) - 1)).isOpen.isClosed_compl
  have h1 : Set.range (basicOpenReciprocalEmbedding k M ρ F).base ⊆
      ((((extendedAffineSpace k M).basicOpen
        (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F) - 1) : (extendedAffineSpace k M).Opens) :
          Set ↥(extendedAffineSpace k M))ᶜ) := by
    rintro z ⟨y, rfl⟩
    intro hz
    have hz' : y ∈ (basicOpenReciprocalEmbedding k M ρ F) ⁻¹ᵁ ((extendedAffineSpace k M).basicOpen
        (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F) - 1)) := hz
    rw [Scheme.preimage_basicOpen] at hz'
    have hy : y ∈ (↑(A.basicOpen F) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (basicOpenReciprocalEmbedding k M ρ F)))
          (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F) - 1)) := hz'
    rw [h0] at hy
    exact false_of_is_unit_map_zero _
      (((↑(A.basicOpen F) : Scheme.{u}).mem_basicOpen _ y (Opens.mem_top y)).mp hy)
  have h2 : ((((extendedAffineSpace k M).basicOpen
      (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F) - 1) : (extendedAffineSpace k M).Opens) :
        Set ↥(extendedAffineSpace k M))ᶜ) ⊆ Set.range (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι.base := by
    intro x hx
    have hx' : x ∉ (extendedAffineSpace k M).basicOpen
        (extraCoord k M * extendedSection k M (ambientSectionLift k M ρ F) - 1) := hx
    rw [(extendedAffineSpace k M).mem_basicOpen _ x (Opens.mem_top x)] at hx'
    have hmem : x ∈ (extendedAffineSpace k M).basicOpen (extendedSection k M (ambientSectionLift k M ρ F)) := by
      rw [(extendedAffineSpace k M).mem_basicOpen _ x (Opens.mem_top x)]
      exact is_unit_of_mul_sub_one_nonunit _ (extraCoord k M)
        (extendedSection k M (ambientSectionLift k M ρ F)) hx'
    rw [Scheme.Opens.range_ι]
    exact hmem
  apply IsClosedImmersion.of_isPreimmersion
  exact is_closed_image_in_closed_subset _ hind _ _ heq hC _ hW h1 h2

instance instClosedImmersionReciprocalEmbedding (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basicOpenReciprocalEmbedding k M ρ F) :=
  basic_open_reciprocal_embedding_closed k M ρ F

theorem reciprocal_embedding_over_base (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) (p : A ⟶ Spec (CommRingCat.of k))
    (hp : ρ ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M)) = p) :
    basicOpenReciprocalEmbedding k M ρ F ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (A.basicOpen F).ι ≫ p := by
  have h1 := reciprocal_embedding_on_open_proj k M ρ F
  have h2 : reciprocalEmbeddingOnOpen k M ρ F ≫ (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι ≫ affineSumLeftProjection k M 1 ≫
        affineSpaceProjection k (ULift.{u, 0} (Fin M)) =
      (A.basicOpen F).ι ≫ ρ ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M)) := by
    rw [← Category.assoc ((extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι) (affineSumLeftProjection k M 1),
      ← Category.assoc (reciprocalEmbeddingOnOpen k M ρ F), h1, Category.assoc]
  show (reciprocalEmbeddingOnOpen k M ρ F ≫ (extendedBasicOpen k M (ambientSectionLift k M ρ F)).ι) ≫
      affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = (A.basicOpen F).ι ≫ p
  rw [Category.assoc, ← left_projection_comp_structure k M 1, h2, hp]

private theorem local_coordinates_comp_open_inclusion {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k)) (O : Y.Opens) (g : X ⟶ (↑O : Scheme.{u})) {c : ℕ}
    (hcg : IsClosedImmersion g) (hCompClosedImmersion : IsClosedImmersion (g ≫ O.ι))
    (h : HasSmoothLocalEquations (O.ι ≫ s) g c) :
    HasSmoothLocalEquations s (g ≫ O.ι) c := by
  have := hcg
  have := hCompClosedImmersion
  rw [has_smooth_local_equations_iff]
  intro x
  obtain ⟨U, hxU, q, hq, hqs, hLocalProp⟩ := (has_smooth_local_equations_iff (O.ι ≫ s) g c).1 h x
  obtain ⟨W, ψ, hWOpenSpec, hψ, hmem⟩ :
      ∃ (W : Y.Opens) (ψ : (↑W : Scheme.{u}) ⟶ (↑U : Scheme.{u})),
        IsIso ψ ∧ ψ ≫ (U.ι ≫ O.ι) = W.ι ∧ (g ≫ O.ι).base x ∈ W := by
    have hrange : Set.range (U.ι ≫ O.ι).base =
        Set.range (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι.base := by
      rw [Scheme.Opens.range_ι]
      rfl
    refine ⟨Scheme.Hom.opensRange (U.ι ≫ O.ι),
      (IsOpenImmersion.isoOfRangeEq (U.ι ≫ O.ι)
        (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι hrange).inv, inferInstance,
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrange, ?_⟩
    have hxr : g.base x ∈ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨y, hy⟩ := hxr
    exact ⟨y, congrArg (⇑O.ι) hy⟩
  have := hWOpenSpec
  refine ⟨W, hmem, ψ ≫ q, ?_, ?_, ?_⟩
  · have : Smooth q := hq
    infer_instance
  · rw [Category.assoc, hqs, ← hψ]
    simp only [Category.assoc]
  · rw [restrict_ideal_eq_comap] at hLocalProp
    rw [restrict_ideal_eq_comap, ← hψ, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, comap_ker_comp_open_immersion g O.ι, hLocalProp,
      Scheme.IdealSheafData.comap_comp]

private noncomputable def reciprocalTranslationSection (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((↑(extendedBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extraCoord k M) +
    ((extendedSectionUnit k M G)⁻¹).val

private theorem reciprocal_translation_section_eq (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    reciprocalTranslationSection k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (extendedBasicOpen k M G).ι)) (extraCoord k M) +
        ((extendedSectionUnit k M G)⁻¹).val :=
  rfl

private theorem reciprocal_translation_is_iso (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (substitutionOnOpen k M G (reciprocalTranslationSection k M G)) :=
  is_iso_add_reciprocal_substitution k M G

private theorem reciprocal_graph_local_coordinates (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u)
    [Field k] (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ]
    (G : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ leftBlockInclusion k M 1).base).obj (extendedBasicOpen k M G))
    (e : (↑V : Scheme.{u}) ⟶ (↑(extendedBasicOpen k M G) : Scheme.{u}))
    (hce : IsClosedImmersion e)
    (hEmbeddingCompClosed : IsClosedImmersion (e ≫ (extendedBasicOpen k M G).ι))
    (hChartComm : e ≫ (extendedBasicOpen k M G).ι ≫ affineSumLeftProjection k M 1 = V.ι ≫ ρ)
    (hrel : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (extendedBasicOpen k M G).ι)))
      (extraCoord k M * extendedSection k M G) = 1)
    (h : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M))) ρ c) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (e ≫ (extendedBasicOpen k M G).ι) (c + 1) := by
  subst hV
  have := hce
  have : IsIso (substitutionOnOpen k M G (reciprocalTranslationSection k M G)) := reciprocal_translation_is_iso k M G
  have hE : ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G) ≫
      (asIso (substitutionOnOpen k M G (reciprocalTranslationSection k M G))).hom = e := by
    show ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G) ≫ substitutionOnOpen k M G (reciprocalTranslationSection k M G) = e
    rw [← cancel_mono (extendedBasicOpen k M G).ι, Category.assoc, substitution_on_open_comp_inclusion]
    have hCompEq : (e ≫ (extendedBasicOpen k M G).ι) ≫
          affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G) ≫
            extraCoordSubstitution k M G (reciprocalTranslationSection k M G)) ≫
          affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, Category.assoc, extra_coord_substitution_over_base,
        ← Category.assoc ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G), morphismRestrict_ι,
        ← left_projection_comp_structure k M 1, ← Category.assoc (extendedBasicOpen k M G).ι, ← Category.assoc e, hChartComm]
      simp only [Category.assoc]
      rw [leftBlockInclusion_leftProj_assoc]
    refine AffineSpace.hom_ext ?_ ?_
    · exact hCompEq.symm
    · intro i
      obtain ⟨j⟩ := i
      cases j with
      | inl a =>
        have hl : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (extendedBasicOpen k M G).ι)))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (extendedBasicOpen k M G).ι ≫ affineSumLeftProjection k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [← left_projection_app_top_coord k M 1 a, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, Category.assoc]
        have hr : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G) ≫
                extraCoordSubstitution k M G (reciprocalTranslationSection k M G))))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (extendedBasicOpen k M G).ι ≫ affineSumLeftProjection k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [hChartComm, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← pullbackCoord_eq (extraCoordSubstitution k M G (reciprocalTranslationSection k M G))
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            extra_coord_substitution_left_coord, pullbackCoord_eq, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, morphismRestrict_ι, ← Category.assoc,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← pullbackCoord_eq (leftBlockInclusion k M 1)
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            pullback_coord_left_block_inl]
        exact hr.trans hl.symm
      | inr b =>
        have hu : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (extendedBasicOpen k M G).ι)))
              (extraCoord k M) *
            (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (extendedBasicOpen k M G).ι)))
              (extendedSection k M G) = 1 := by
          rw [← map_mul]
          exact hrel
        have hX : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (extendedBasicOpen k M G).ι)))
              (extendedSection k M G) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G))) ((extendedSectionUnit k M G).val) := by
          rw [extended_section_unit_val, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, extended_section_eq_pullback, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            Category.assoc, Category.assoc, Category.assoc, leftBlockInclusion_leftProjection,
            Category.comp_id, hChartComm]
        have hw : (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G))) (((extendedSectionUnit k M G)⁻¹).val) *
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G))) ((extendedSectionUnit k M G).val) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have hAppTopEq : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G) ≫
                extraCoordSubstitution k M G (reciprocalTranslationSection k M G)))) (extraCoord k M) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G))) (((extendedSectionUnit k M G)⁻¹).val) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, extra_coord_substitution_extra_coord,
            reciprocal_translation_section_eq, map_add, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, ← Category.assoc, extra_coord_pullback_left_block_zero, zero_add]
        rw [hX] at hu
        rw [← extra_coord_eq_inr k M b, hAppTopEq]
        exact (inv_unique ((mul_comm _ _).trans hu) ((mul_comm _ _).trans hw)).symm
  have H1 : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (ρ ≫ leftBlockInclusion k M 1) (c + 1) := HasSmoothLocalEquations.comp_left_block_inclusion2 hSmooth31 k ρ 1 h
  have H2 := H1.restrict_open (extendedBasicOpen k M G)
  have hres : Scheme.Hom.resLE (ρ ≫ leftBlockInclusion k M 1) (extendedBasicOpen k M G)
      ((Opens.map (ρ ≫ leftBlockInclusion k M 1).base).obj (extendedBasicOpen k M G)) le_rfl =
      ((ρ ≫ leftBlockInclusion k M 1) ∣_ extendedBasicOpen k M G) := by
    rw [← cancel_mono (extendedBasicOpen k M G).ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
  rw [hres] at H2
  have hφ : (asIso (substitutionOnOpen k M G (reciprocalTranslationSection k M G))).hom ≫
        ((extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) =
      (extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    show substitutionOnOpen k M G (reciprocalTranslationSection k M G) ≫
        ((extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) = _
    rw [substitution_on_open_inclusion_assoc, extra_coord_substitution_over_base]
  have hIsoProp := H2.postcomp_iso (asIso (substitutionOnOpen k M G (reciprocalTranslationSection k M G)))
    ((extendedBasicOpen k M G).ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) hφ
  rw [hE] at hIsoProp
  exact local_coordinates_comp_open_inclusion (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
    (extendedBasicOpen k M G) e hce hEmbeddingCompClosed hIsoProp

theorem basic_open_embedding_local_coordinates (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k]
    (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ] (F : ↑(A.presheaf.obj (Opposite.op ⊤)))
    (h : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M))) ρ c) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (M + 1))))
      (basicOpenReciprocalEmbedding k M ρ F ≫
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} M 1) (Spec (CommRingCat.of k))).hom) (c + 1) := by
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ leftBlockInclusion k M 1)))
      (extendedSection k M (ambientSectionLift k M ρ F)) = F := by
    rw [extended_section_eq_pullback, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      leftBlockInclusion_leftProjection, Category.comp_id, pullback_ambient_section_lift]
  have hV : A.basicOpen F =
      (Opens.map (ρ ≫ leftBlockInclusion k M 1).base).obj (extendedBasicOpen k M (ambientSectionLift k M ρ F)) :=
    (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
      (Scheme.preimage_basicOpen (ρ ≫ leftBlockInclusion k M 1)
        (extendedSection k M (ambientSectionLift k M ρ F))).symm
  have key : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (basicOpenReciprocalEmbedding k M ρ F) (c + 1) :=
    reciprocal_graph_local_coordinates hSmooth31 k M c ρ (ambientSectionLift k M ρ F) (A.basicOpen F) hV
      (reciprocalEmbeddingOnOpen k M ρ F)
      (reciprocal_embedding_on_open_closed k M ρ F) (basic_open_reciprocal_embedding_closed k M ρ F)
      (reciprocal_embedding_on_open_proj k M ρ F) (reciprocal_embedding_product_eq_one k M ρ F) h
  exact key.postcomp_iso (affineSpaceReindexIso (liftedFinSumEquiv.{u} M 1) (Spec (CommRingCat.of k)))
    (affineSpaceProjection k (ULift.{u, 0} (Fin (M + 1))))
    (reindex_iso_hom_comp_field_projection k (liftedFinSumEquiv.{u} M 1))

end SchemeGeometry

end
