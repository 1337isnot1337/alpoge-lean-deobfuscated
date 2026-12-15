/- Reading edition
Combines existing smooth local equations with additional equations on a basic open to
obtain c + q smooth local equations for an extended affine closed immersion.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.S.SmoothLocalEquationTransport
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.S.SmoothLocalEquationsUnderZeroExtension
import R.AdditionalResults.A.AffineSpaceCoordinateProducts
import R.AdditionalResults.E.EventualAffineEmbeddingEquations
import R.AdditionalResults.A.AffineReindexingAndOneCoordinateExtension
import R.AdditionalResults.A.AffineCoordinateAndEquationMap
import R.AdditionalResults.A.AffineCoordinateBlockClosedImmersions
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

noncomputable abbrev BlockAffineSpace (k : Type u) [Field k] (M n : ℕ) : Scheme.{u} :=
  affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))

private theorem comp_app_top_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ g))) s
      = (ConcreteCategory.hom (Scheme.Hom.appTop f))
        ((ConcreteCategory.hom (Scheme.Hom.appTop g)) s) := by
  have h : Scheme.Hom.appTop (f ≫ g) = Scheme.Hom.appTop g ≫ Scheme.Hom.appTop f := by
    simp [Scheme.Hom.appTop]
  rw [h]
  rfl

theorem graph_map_comp_left_projection (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    coordinateEquationMap k M n q F D ≫ affineSumLeftProjection k M q = D.ι ≫ affineSumLeftProjection k M n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, left_projection_comp_structure, Category.assoc, left_projection_comp_structure, coordinate_equation_map_projection]
  · intro i
    obtain ⟨a⟩ := i
    show (ConcreteCategory.hom (Scheme.Hom.appTop (coordinateEquationMap k M n q F D ≫ affineSumLeftProjection k M q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = (ConcreteCategory.hom (Scheme.Hom.appTop (D.ι ≫ affineSumLeftProjection k M n)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
    rw [comp_app_top_apply, comp_app_top_apply, left_projection_app_top_coord, left_projection_app_top_coord,
      coordinate_equation_map_appTop_inl]

private theorem smooth_of_comp_open_immersion {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (i : Y ⟶ Z) [IsOpenImmersion i] (h : Smooth (f ≫ i)) : Smooth f := by
  have hsq : f ≫ i = 𝟙 X ≫ (f ≫ i) := by simp
  have hp : IsPullback f (𝟙 X) i (f ≫ i) := by
    refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk f (𝟙 X) hsq) ?_
    refine Limits.PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => ?_) (fun s => ?_)
      (fun s m h₁ h₂ => ?_)
    · have hc : s.fst ≫ i = (s.snd ≫ f) ≫ i := by
        rw [Category.assoc]; exact s.condition
      exact ((cancel_mono i).mp hc).symm
    · simp
    · simpa using h₂
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hp.flip h

private theorem ker_subscheme_app_eq_ideal {Z : Scheme.{u}} (I : Z.IdealSheafData)
    (V : Z.affineOpens) :
    RingHom.ker (Scheme.Hom.app I.subschemeι (V : Z.Opens)).hom = I.ideal V := by
  have hinj : Function.Injective ⇑((I.subschemeObjIso V).inv.hom) := by
    intro a b hab
    have h1 : ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom a
        = ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom b := by
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hab]
    simpa using h1
  rw [Scheme.IdealSheafData.subschemeι_app]
  ext x
  simp only [CommRingCat.hom_comp, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom]
  rw [← map_zero ((I.subschemeObjIso V).inv.hom), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem of_ideal_top_ideal_top {Z : Scheme.{u}} [IsAffine Z]
    (J : Ideal Γ(Z, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Z⟩ = J := by
  have h := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).apply_symm_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    Scheme.IdealSheafData.equivOfIsAffine_apply] at h
  exact h

private theorem ideal_sheaf_ext_of_top_eq {Z : Scheme.{u}} [IsAffine Z] {I J : Z.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top Z⟩ = J.ideal ⟨⊤, isAffineOpen_top Z⟩) : I = J := by
  have hI := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply I
  have hEquivApply := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at hI hEquivApply
  rw [← hI, ← hEquivApply, h]

private theorem of_ideal_top_sup {Z : Scheme.{u}} [IsAffine Z] (I J : Ideal Γ(Z, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  refine ideal_sheaf_ext_of_top_eq ?_
  simp only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, of_ideal_top_ideal_top]

private theorem comap_of_ideal_top_span {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (s : Set Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span s)).comap f =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop f)) '' s)) := by
  rw [Scheme.IdealSheafData.comap_of_ideal_top, Ideal.map_span]

private theorem origin_ideal_eq_span_coords (k : Type u) [Field k] (m : ℕ) :
    coordinateSubspaceIdeal k m Finset.univ =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range (fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)))) := by
  rw [coordinate_subspace_ideal_eq, Finset.coe_univ, Set.image_univ]

private theorem closed_immersion_ker_eq_of_ideal_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsClosedImmersion f] :
    Scheme.Hom.ker f =
      Scheme.IdealSheafData.ofIdealTop
        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f))) := by
  have : IsIso (Scheme.Hom.toImage f) := inferInstance
  have hc : Scheme.Hom.toImage f ≫ (Scheme.Hom.ker f).subschemeι = f :=
    Scheme.Hom.toImage_imageι f
  have h2 : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop (inv (Scheme.Hom.toImage f))))
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) z) = z := by
    intro z
    have hz := (comp_app_top_apply (inv (Scheme.Hom.toImage f))
      (Scheme.Hom.toImage f) z).symm
    rw [IsIso.inv_hom_id] at hz
    simpa using hz
  have hinj : Function.Injective
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) := by
    intro a b hab
    have ha := h2 a
    rw [hab, h2 b] at ha
    exact ha.symm
  have happ : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) z
      = (CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f)))
        ((CommRingCat.Hom.hom (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) z) := by
    intro z
    conv_lhs => rw [← hc]
    rw [comp_app_top_apply]
  have hKerAppTop : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) =
      RingHom.ker (CommRingCat.Hom.hom
        (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) := by
    ext z
    simp only [RingHom.mem_ker]
    rw [happ z]
    constructor
    · intro hz
      apply hinj
      rw [hz, map_zero]
    · intro hz
      rw [hz, map_zero]
  refine ideal_sheaf_ext_of_top_eq ?_
  rw [of_ideal_top_ideal_top,
    ← ker_subscheme_app_eq_ideal (Scheme.Hom.ker f) ⟨⊤, isAffineOpen_top Y⟩]
  exact hKerAppTop.symm

private theorem origin_ideal_reindex_eq_sup (k : Type u) [Field k] (c q : ℕ) :
    (coordinateSubspaceIdeal k (c + q) Finset.univ).comap
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} c q) (Spec (CommRingCat.of k))).hom
      = (coordinateSubspaceIdeal k c Finset.univ).comap (affineSumLeftProjection k c q)
        ⊔ (coordinateSubspaceIdeal k q Finset.univ).comap (affineSumRightProjection k c q) := by
  have h1 : ∀ i : ULift.{u, 0} (Fin (c + q)),
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} c q) (Spec (CommRingCat.of k))).hom))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = AffineSpace.coord (Spec (CommRingCat.of k)) ((liftedFinSumEquiv.{u} c q).symm i) := by
    intro i
    simp [affineSpaceReindexIso]
  have h2 : ∀ a : Fin c,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSumLeftProjection k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inl a) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro a
    simp
  have h3 : ∀ b : Fin q,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSumRightProjection k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inr b) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro b
    simp
  have hAppTopEq :
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} c q) (Spec (CommRingCat.of k))).hom)) ''
        Set.range (fun i : Fin (c + q) =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i))
      = (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSumLeftProjection k c q))) ''
          Set.range (fun a : Fin c =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)))
        ∪ (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSumRightProjection k c q))) ''
          Set.range (fun b : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [h1]
      rcases hSymmEq2 : ((liftedFinSumEquiv.{u} c q).symm (ULift.up.{u, 0} i)).down with a | b
      · refine Or.inl ⟨_, ⟨a, rfl⟩, ?_⟩
        rw [h2]
        have hIndexEq22 : ULift.up.{u, 0} (Sum.inl a : Fin c ⊕ Fin q)
            = (liftedFinSumEquiv.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← hSymmEq2]
        rw [hIndexEq22]
      · refine Or.inr ⟨_, ⟨b, rfl⟩, ?_⟩
        rw [h3]
        have hIndexEq22 : ULift.up.{u, 0} (Sum.inr b : Fin c ⊕ Fin q)
            = (liftedFinSumEquiv.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← hSymmEq2]
        rw [hIndexEq22]
    · rintro (⟨y, ⟨a, rfl⟩, rfl⟩ | ⟨y, ⟨b, rfl⟩, rfl⟩)
      · refine ⟨_, ⟨((liftedFinSumEquiv.{u} c q) (ULift.up.{u, 0} (Sum.inl a))).down, rfl⟩, ?_⟩
        rw [h1, h2]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
      · refine ⟨_, ⟨((liftedFinSumEquiv.{u} c q) (ULift.up.{u, 0} (Sum.inr b))).down, rfl⟩, ?_⟩
        rw [h1, h3]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
  rw [origin_ideal_eq_span_coords, origin_ideal_eq_span_coords,
    origin_ideal_eq_span_coords, comap_of_ideal_top_span, comap_of_ideal_top_span,
    comap_of_ideal_top_span, ← of_ideal_top_sup, ← Ideal.span_union, hAppTopEq]

theorem smooth_local_equations_of_graph (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k]
    {A A' : Scheme.{u}} [IsAffine A] [IsAffine A'] (M c n q : ℕ)
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (hρ : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M))) ρ c)
    (g : A' ⟶ A)
    (ρ' : A' ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))) [IsClosedImmersion ρ']
    (hcomm : ρ' ≫ affineSumLeftProjection k M n = g ≫ ρ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (Δ : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (hKerEq14 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ')) =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSumLeftProjection k M n)))
          (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
        Ideal.span (Set.range F))
    (hD : ρ' ⁻¹ᵁ ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤)
    (hsmooth : Smooth (coordinateEquationMap k M n q F
      ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin n))) ρ' (c + q) := by
  classical
  have hBasicAffine : IsAffine
      (((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).toScheme) :=
    (isAffineOpen_top (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n)))).basicOpen Δ
  have hKerEq : Scheme.Hom.ker ρ' =
      (Scheme.Hom.ker ρ).comap (affineSumLeftProjection k M n) ⊔
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F)) := by
    rw [closed_immersion_ker_eq_of_ideal_top ρ', hKerEq14, of_ideal_top_sup,
      closed_immersion_ker_eq_of_ideal_top ρ, Scheme.IdealSheafData.comap_of_ideal_top]
  have hComapEq2 : (coordinateSubspaceIdeal k q Finset.univ).comap
        (coordinateEquationMap k M n q F ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
          ≫ affineSumRightProjection k M q)
      = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap
          ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι := by
    have hAppTopEq :
        ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            (coordinateEquationMap k M n q F
              ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ affineSumRightProjection k M q))) ''
          Set.range (fun j : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
        = ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) ''
          Set.range F := by
      rw [← Set.range_comp, ← Set.range_comp]
      refine congrArg Set.range (funext fun j => ?_)
      show (ConcreteCategory.hom (Scheme.Hom.appTop
            (coordinateEquationMap k M n q F
              ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ affineSumRightProjection k M q)))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
          = (ConcreteCategory.hom (Scheme.Hom.appTop
              ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) (F j)
      rw [comp_app_top_apply, right_projection_app_top_coord, coordinate_equation_map_appTop_inr]
    rw [origin_ideal_eq_span_coords, comap_of_ideal_top_span,
      comap_of_ideal_top_span, hAppTopEq]
  intro x
  obtain ⟨U₀, hU₀, q₀, hq0, hSmoothU0, hLocalModel2⟩ := hρ (g.base x)
  have := hq0
  have hProjMem : (affineSumLeftProjection k M n).base (ρ'.base x) ∈ U₀ := by
    have hb : (ρ' ≫ affineSumLeftProjection k M n).base x = (g ≫ ρ).base x := by rw [hcomm]
    simpa using (hb ▸ hU₀ : _)
  have hBasicMem : ρ'.base x ∈
      (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    have hx : x ∈ ρ' ⁻¹ᵁ ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) := by
      rw [hD]; trivial
    exact hx
  set U : (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens :=
    (affineSumLeftProjection k M n ⁻¹ᵁ U₀) ⊓
      ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) with hUDef2
  have hULe : U ≤ (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    rw [hUDef2]; exact inf_le_right
  set G : U.toScheme ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
    (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).homOfLE hULe ≫
      coordinateEquationMap k M n q F ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
    with hGEq2
  have hCommSq2 : G ≫ affineSumLeftProjection k M q = U.ι ≫ affineSumLeftProjection k M n := by
    rw [hGEq2, Category.assoc, graph_map_comp_left_projection, ← Category.assoc, Scheme.homOfLE_ι]
  have hsub : Set.range ⇑G.base ⊆ Set.range ⇑(affineSumLeftProjection k M q ⁻¹ᵁ U₀).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨z, rfl⟩
    have hz : (G ≫ affineSumLeftProjection k M q).base z = (U.ι ≫ affineSumLeftProjection k M n).base z := by rw [hCommSq2]
    have hz' : (affineSumLeftProjection k M q).base (G.base z) = (affineSumLeftProjection k M n).base (U.ι.base z) := by
      simpa using hz
    show (affineSumLeftProjection k M q).base (G.base z) ∈ U₀
    rw [hz']
    have hzU : U.ι.base z ∈ U := z.2
    exact hzU.1
  set L : U.toScheme ⟶ (affineSumLeftProjection k M q ⁻¹ᵁ U₀).toScheme :=
    IsOpenImmersion.lift (affineSumLeftProjection k M q ⁻¹ᵁ U₀).ι G hsub with hLDef
  have hLiftComp2 : L ≫ (affineSumLeftProjection k M q ⁻¹ᵁ U₀).ι = G :=
    IsOpenImmersion.lift_fac _ _ hsub
  have hGSmooth : Smooth G := by
    rw [hGEq2]
    have := hsmooth
    infer_instance
  have hLSmooth : Smooth L := by
    refine smooth_of_comp_open_immersion L (affineSumLeftProjection k M q ⁻¹ᵁ U₀).ι ?_
    rw [hLiftComp2]; exact hGSmooth
  set P : (affineSumLeftProjection k M q ⁻¹ᵁ U₀).toScheme ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin c ⊕ Fin q)) :=
    extendByRightCoordinates k M q c U₀ q₀ with hPEq
  have hPSmooth : Smooth P := smooth_extend_by_right hSmooth31 k M q c U₀ q₀ hSmoothU0
  set chartMap : U.toScheme ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin (c + q))) :=
    L ≫ P ≫ (affineSpaceReindexIso (liftedFinSumEquiv.{u} c q) (Spec (CommRingCat.of k))).hom
    with hComapEq
  refine ⟨U, ⟨hProjMem, hBasicMem⟩, chartMap, ?_, ?_, ?_⟩
  · have := hLSmooth
    have := hPSmooth
    rw [hComapEq]
    infer_instance
  · rw [hComapEq, Category.assoc, Category.assoc,
      reindex_iso_hom_comp_field_projection, hPEq, extend_by_right_comp_structure, ← Category.assoc,
      hLiftComp2, hGEq2, Category.assoc, coordinate_equation_map_projection, ← Category.assoc, Scheme.homOfLE_ι]
  · have hA : (coordinateSubspaceIdeal k c Finset.univ).comap (L ≫ P ≫ affineSumLeftProjection k c q)
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ affineSumLeftProjection k M n) := by
      rw [hPEq, ← restrict_left_comp_eq_extend_left k M q c U₀ q₀ hSmoothU0,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← hLocalModel2,
        restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, hLiftComp2, hCommSq2]
    have hB : (coordinateSubspaceIdeal k q Finset.univ).comap (L ≫ P ≫ affineSumRightProjection k c q)
        = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [hPEq, extend_by_right_comp_right_projection, ← Category.assoc, hLiftComp2, hGEq2, Category.assoc,
        Scheme.IdealSheafData.comap_comp, hComapEq2, ← Scheme.IdealSheafData.comap_comp,
        Scheme.homOfLE_ι]
    have key : (coordinateSubspaceIdeal k (c + q) Finset.univ).comap chartMap
        = (coordinateSubspaceIdeal k c Finset.univ).comap (L ≫ P ≫ affineSumLeftProjection k c q)
          ⊔ (coordinateSubspaceIdeal k q Finset.univ).comap (L ≫ P ≫ affineSumRightProjection k c q) := by
      rw [hComapEq, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
        origin_ideal_reindex_eq_sup, Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.comap_sup]
      simp only [← Scheme.IdealSheafData.comap_comp]
    have hRestrictKer : restrictIdeal2 (Scheme.Hom.ker ρ') U
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ affineSumLeftProjection k M n)
          ⊔ (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [restrict_ideal_eq_comap, hKerEq, Scheme.IdealSheafData.comap_sup,
        ← Scheme.IdealSheafData.comap_comp]
    rw [hRestrictKer, key, hA, hB]

theorem local_equations_of_graph_hypothesis (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hgr : SmoothAffinePresentationHypothesis.{u}) : EventualAffineEmbeddingProperty.{u} := by
  intro k _ _ X Y A pointBox hPullbackType hIterBound _ _ _ _ i _ hi M c ρ _ hρ hCoe r h _ hh y
  obtain ⟨V, hyV, hAffineOpen, A', hCombo12Le, hAPrimeAux, hAPrimeMap, hAPrimeCompat, hAPrimeSpec, g, hScale, hgComp, j, hjSpec,
    hPresAux, n, q, hnLeQ, σ, hSigmaSpec7, hSigmaSpec9, F, Δ, hDelta11, hDTop, hFinal12⟩ :=
      hgr k X Y A pointBox hPullbackType hIterBound i hi M ρ hρ r h hh y
  have := hAPrimeAux
  have := hSigmaSpec7
  refine ⟨V, hyV, hAffineOpen, A', hCombo12Le, hAPrimeAux, hAPrimeMap, hAPrimeCompat, hAPrimeSpec, g, hScale, hgComp, j, hjSpec, hPresAux,
    n, by omega, ?_⟩
  intro N hN
  obtain ⟨p, rfl⟩ : ∃ p, N = n + p := ⟨N - n, by omega⟩
  rw [show M + (n + p) = M + n + p from by omega,
    show c + (n + p - r) = c + q + p from by omega]
  have hcc : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      σ (c + q) :=
    smooth_local_equations_of_graph hSmooth31 k M c n q ρ hCoe g σ hSigmaSpec9 F Δ hDelta11 hDTop hFinal12
  have hHomogeneous : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (M + n))))
      (σ ≫ (affineSpaceReindexIso (liftedFinSumEquiv.{u} M n) (Spec (CommRingCat.of k))).hom)
      (c + q) :=
    HasSmoothLocalEquations.postcomp_iso hcc
      (affineSpaceReindexIso (liftedFinSumEquiv.{u} M n) (Spec (CommRingCat.of k)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin (M + n))))
      (reindex_iso_hom_comp_field_projection k (liftedFinSumEquiv.{u} M n))
  have : IsClosedImmersion
      (σ ≫ (affineSpaceReindexIso (liftedFinSumEquiv.{u} M n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  have hEvalSmul := HasSmoothLocalEquations.comp_left_block_inclusion_reindex hSmooth31 k
      (σ ≫ (affineSpaceReindexIso (liftedFinSumEquiv.{u} M n) (Spec (CommRingCat.of k))).hom) p hHomogeneous
  refine ⟨(σ ≫ (affineSpaceReindexIso (liftedFinSumEquiv.{u} M n) (Spec (CommRingCat.of k))).hom) ≫
      leftBlockInclusion k (M + n) p ≫
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} (M + n) p) (Spec (CommRingCat.of k))).hom,
    inferInstance, ?_, hEvalSmul⟩
  have hCompEq : leftBlockInclusion k (M + n) p ≫
      (affineSpaceReindexIso (liftedFinSumEquiv.{u} (M + n) p) (Spec (CommRingCat.of k))).hom ≫
        affineSpaceProjection k (ULift.{u, 0} (Fin (M + n + p)))
      = affineSpaceProjection k (ULift.{u, 0} (Fin (M + n))) := by
    rw [reindex_iso_hom_comp_field_projection, left_block_inclusion_over_base]
  simp only [Category.assoc]
  rw [hCompEq, reindex_iso_hom_comp_field_projection, ← left_projection_comp_structure, ← Category.assoc,
    hSigmaSpec9, Category.assoc, hρ, hgComp]

end SchemeGeometry

end
