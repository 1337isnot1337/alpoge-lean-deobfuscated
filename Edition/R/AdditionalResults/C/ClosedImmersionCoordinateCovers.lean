/- Reading edition
Constructs affine coordinate covers for closed immersions of positive coordinate
codimension, factors the pulled-back immersion through a smooth Cartier divisor, and
identifies the resulting pushforward ideals.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmptyBoundaryOnSmoothSchemes
import R.AdditionalResults.F.FlatBaseChangeAndIdealSheafDescent
import R.AdditionalResults.A.AffineOpenNeighborhoods
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.S.SmoothClosedSubschemeOrderAndDimension
import R.AdditionalResults.C.CoordinateCoverGeometryAndIdeals
import R.AdditionalResults.S.StrictTransformClosedImmersionPushforward
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

abbrev unitMultiplicityProblem (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) : ResolutionProblem.{u} :=
  { base := k, scheme := Y, structureMap2 := q, ideal := J, mult := 1, boundary := [] }

@[simp] theorem unit_multiplicity_problem_scheme (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (unitMultiplicityProblem k Y q J).scheme = Y := rfl

@[simp] theorem unit_multiplicity_problem_structure_map (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (unitMultiplicityProblem k Y q J).structureMap2 = q := rfl

@[simp] theorem unit_multiplicity_problem_ideal (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (unitMultiplicityProblem k Y q J).ideal = J := rfl

def HasLocalJacobianCharts {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ x : X', ∃ (W : X'.Opens) (_ : x ∈ W) (n : ℕ), Nonempty (EtaleCoordinateChart p W n)

private theorem of_ideal_top_mono {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop J := by
  intro U
  exact Ideal.map_mono h

theorem EtaleCoordinateChart.coordinate_ideal_mono {Y : Scheme.{u}} {k : Type u} [Field k]
    {p : Y ⟶ Spec (CommRingCat.of k)} {U : Y.Opens} {m : ℕ} (ch : EtaleCoordinateChart p U m)
    {S S' : Finset (Fin m)} (h : S ⊆ S') :
    ch.coordinateIdeal S ≤ ch.coordinateIdeal S' := by
  simp only [EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_subspace_ideal_eq]
  apply Scheme.IdealSheafData.comap_mono
  apply of_ideal_top_mono
  apply Ideal.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.mpr (h (Finset.mem_coe.mp hi)), rfl⟩

private theorem ker_support_eq_range {X X' : Scheme.{u}} (τ : X ⟶ X') [IsClosedImmersion τ] :
    (↑(Scheme.Hom.ker τ).support : Set X') = Set.range τ.base := by
  have h1 : ∀ z, ((SchemeGeometry.kerSubschemeIso τ).hom ≫ τ).base z
      = (Scheme.Hom.ker τ).subschemeι.base z := by
    intro z
    rw [SchemeGeometry.ker_subscheme_iso_hom_comp τ]
  have h2 : ∀ x, ((SchemeGeometry.kerSubschemeIso τ).inv ≫ (Scheme.Hom.ker τ).subschemeι).base x
      = τ.base x := by
    intro x
    rw [SchemeGeometry.ker_subscheme_iso_inv_comp τ]
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact ⟨(SchemeGeometry.kerSubschemeIso τ).hom.base z, h1 z⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨(SchemeGeometry.kerSubschemeIso τ).inv.base x, h2 x⟩

theorem restrict_ker_eq_top_of_disjoint {X X' : Scheme.{u}} (τ : X ⟶ X')
    [IsClosedImmersion τ] (U : X'.Opens) (h : ∀ x : X, τ.base x ∉ U) :
    restrictIdeal2 τ.ker U = ⊤ := by
  rw [restrict_ideal_eq_comap, Scheme.IdealSheafData.eq_top_iff_support_empty, support_comap_eq_preimage,
    ker_support_eq_range τ]
  refine Set.subset_empty_iff.mp ?_
  rintro y ⟨x, hx⟩
  refine absurd ?_ (h x)
  rw [hx]
  exact y.2

structure AdaptedAffineChart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Type u where
  opens : X'.Opens
  hOpensAffine : IsAffineOpen opens
  numCoords : ℕ
  chart2 : EtaleCoordinateChart p opens numCoords
  coordSet : Finset (Fin numCoords)
  coordSetCard : coordSet.card = c
  coord : Fin numCoords
  hCoordMem14 : coord ∈ coordSet
  kerEqCoordIdeal : restrictIdeal2 τ.ker opens = chart2.coordinateIdeal coordSet

private theorem restrict_coordinate_ideal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (ch : EtaleCoordinateChart p U m)
    (h : V ≤ U) (S : Finset (Fin m)) :
    (ch.restrict2 h).coordinateIdeal S = (ch.coordinateIdeal S).comap (X.homOfLE h) := by
  simp only [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.restrict_map4]
  rw [Scheme.IdealSheafData.comap_comp]

theorem exists_adapted_chart_at_image {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) (hc : 1 ≤ c)
    (hcodim : IsLocallyCoordinateSubspace p τ c) :
    ∀ x : X, ∃ A : AdaptedAffineChart p τ c, τ.base x ∈ A.opens := by
  intro x
  obtain ⟨U, hxU, m, ch, S, hcard, hKerEq14⟩ := hcodim x
  obtain ⟨V, hxV, hVU⟩ := AlgebraicGeometry.Scheme.exists_affineOpen_mem_le hxU
  have hSNonempty : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j, hj⟩ := hSNonempty
  refine ⟨⟨(V : X'.Opens), V.2, m, ch.restrict2 hVU, S, hcard, j, hj, ?_⟩, hxV⟩
  rw [restrict_ideal_of_le (Scheme.Hom.ker τ) hVU, hKerEq14,
    restrict_coordinate_ideal ch hVU S]

structure ComplementAffineChart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') : Type u where
  opens : X'.Opens
  hOpensAffine : IsAffineOpen opens
  numCoords : ℕ
  chart2 : EtaleCoordinateChart p opens numCoords
  not_mem : ∀ x : X, τ.base x ∉ opens

theorem exists_complement_chart_at {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') [IsClosedImmersion τ]
    (hJacobian4 : HasLocalJacobianCharts p) (y : X') (hy : ∀ x : X, τ.base x ≠ y) :
    ∃ F : ComplementAffineChart p τ, y ∈ F.opens := by
  obtain ⟨W, hyMemW, n, ⟨ch⟩⟩ := hJacobian4 y
  have hclosed : IsClosed (Set.range τ.base) := by
    rw [← ker_support_eq_range τ]
    exact (Scheme.Hom.ker τ).support.2
  have hopen : IsOpen ((W : Set X') ∩ (Set.range τ.base)ᶜ) :=
    W.isOpen.inter hclosed.isOpen_compl
  have hyNotMemRange : y ∉ Set.range τ.base := by
    rintro ⟨x, hx⟩
    exact hy x hx
  set O : X'.Opens := ⟨(W : Set X') ∩ (Set.range τ.base)ᶜ, hopen⟩
  have hyMemO : y ∈ O := Set.mem_inter hyMemW hyNotMemRange
  obtain ⟨U, hyU, hULeO⟩ := AlgebraicGeometry.Scheme.exists_affineOpen_mem_le hyMemO
  have hUW : (U : X'.Opens) ≤ W := by
    intro z hz
    exact (hULeO hz).1
  refine ⟨⟨(U : X'.Opens), U.2, n, ch.restrict2 hUW, ?_⟩, hyU⟩
  intro x hx
  exact (hULeO hx).2 ⟨x, rfl⟩

def combinedOpens {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedAffineChart p τ c) (B : β → ComplementAffineChart p τ) : α ⊕ β → X'.Opens
  | Sum.inl a => (A a).opens
  | Sum.inr b => (B b).opens

@[simp] theorem combined_opens_inl {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedAffineChart p τ c) (B : β → ComplementAffineChart p τ) (a : α) :
    combinedOpens A B (Sum.inl a) = (A a).opens := rfl

@[simp] theorem combined_opens_inr {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedAffineChart p τ c) (B : β → ComplementAffineChart p τ) (b : β) :
    combinedOpens A B (Sum.inr b) = (B b).opens := rfl

def combinedCoordinateIdeal {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedAffineChart p τ c) (B : β → ComplementAffineChart p τ) :
    (i : α ⊕ β) → (combinedOpens A B i).toScheme.IdealSheafData
  | Sum.inl a => (A a).chart2.coordinateIdeal {(A a).coord}
  | Sum.inr _ => ⊤

theorem combined_coordinate_ideal_inl {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedAffineChart p τ c) (B : β → ComplementAffineChart p τ) (a : α) :
    combinedCoordinateIdeal A B (Sum.inl a) = (A a).chart2.coordinateIdeal {(A a).coord} := rfl

theorem combined_coordinate_ideal_inr {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedAffineChart p τ c) (B : β → ComplementAffineChart p τ) (b : β) :
    combinedCoordinateIdeal A B (Sum.inr b) = ⊤ := rfl

structure ClosedImmersionChart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (I : X.IdealSheafData) (c : ℕ) :
    Type (u + 1) where
  hValid5 : CoordinateCoverResolution.CoordinateCoverData (unitMultiplicityProblem k X' p (pushforwardIdeal τ I))
  covers : iSup hValid5.opens = ⊤
  hOpensAffine : ∀ i : hValid5.idx, IsAffineOpen (hValid5.opens i)
  existsChart : ∀ i : hValid5.idx, ∃ n : ℕ,
    Nonempty (EtaleCoordinateChart p (hValid5.opens i) n)
  hLocalChartCover : ∀ i : hValid5.idx, hValid5.ideals3 i = ⊤ ∨
    ∃ (n : ℕ) (ch : EtaleCoordinateChart p (hValid5.opens i) n) (j : Fin n),
      hValid5.ideals3 i = ch.coordinateIdeal {j}
  adapted : ∀ i : hValid5.idx,
    (hValid5.ideals3 i = ⊤ ∧ ∀ x : X, τ.base x ∉ hValid5.opens i) ∨
    ∃ (n : ℕ) (ch : EtaleCoordinateChart p (hValid5.opens i) n) (S : Finset (Fin n)) (j : Fin n),
      S.card = c ∧ j ∈ S ∧
        restrictIdeal2 τ.ker (hValid5.opens i) = ch.coordinateIdeal S ∧
        hValid5.ideals3 i = ch.coordinateIdeal {j}

theorem nonempty_closed_immersion_chart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : IsLocallyCoordinateSubspace p τ c) (hJacobian4 : HasLocalJacobianCharts p) :
    Nonempty (ClosedImmersionChart p τ I c) := by
  classical
  have hCompactSpec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of k))) := by
    have h := (AlgebraicGeometry.isAffineOpen_top (Spec (CommRingCat.of k))).isCompact
    rwa [TopologicalSpace.Opens.coe_top] at h
  have hCompactX : IsCompact (Set.univ : Set ↥X') := by
    have h := AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ hCompactSpec
    rwa [Set.preimage_univ] at h
  have hcover : ∀ y : ↥X', ∃ q : AdaptedAffineChart p τ c ⊕ ComplementAffineChart p τ,
      y ∈ combinedOpens (fun a : AdaptedAffineChart p τ c => a) (fun b : ComplementAffineChart p τ => b) q := by
    intro y
    by_cases hy : ∃ x : ↥X, τ.base x = y
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨A, hA⟩ := exists_adapted_chart_at_image p τ c hc hcodim x
      refine ⟨Sum.inl A, ?_⟩
      rw [← hx]
      exact hA
    · push Not at hy
      obtain ⟨F, hF⟩ := exists_complement_chart_at p τ hJacobian4 y hy
      exact ⟨Sum.inr F, hF⟩
  have hsub : (Set.univ : Set ↥X') ⊆
      ⋃ q : AdaptedAffineChart p τ c ⊕ ComplementAffineChart p τ,
        ((combinedOpens (fun a : AdaptedAffineChart p τ c => a) (fun b : ComplementAffineChart p τ => b) q :
          X'.Opens) : Set ↥X') := by
    intro y _
    obtain ⟨q, hq⟩ := hcover y
    exact Set.mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht⟩ := hCompactX.elim_finite_subcover
    (fun q : AdaptedAffineChart p τ c ⊕ ComplementAffineChart p τ =>
      ((combinedOpens (fun a : AdaptedAffineChart p τ c => a) (fun b : ComplementAffineChart p τ => b) q :
        X'.Opens) : Set ↥X'))
    (fun q => (combinedOpens (fun a : AdaptedAffineChart p τ c => a) (fun b : ComplementAffineChart p τ => b) q).isOpen)
    hsub
  refine ⟨⟨⟨{ q : AdaptedAffineChart p τ c ⊕ ComplementAffineChart p τ // q ∈ t }, inferInstance,
    fun q => combinedOpens (fun a : AdaptedAffineChart p τ c => a) (fun b : ComplementAffineChart p τ => b) q.1,
    fun q => combinedCoordinateIdeal (fun a : AdaptedAffineChart p τ c => a)
      (fun b : ComplementAffineChart p τ => b) q.1⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨q, hqt, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨q, hqt⟩, hq⟩
  · rintro ⟨A | F, _⟩
    · exact A.hOpensAffine
    · exact F.hOpensAffine
  · rintro ⟨A | F, _⟩
    · exact ⟨A.numCoords, ⟨A.chart2⟩⟩
    · exact ⟨F.numCoords, ⟨F.chart2⟩⟩
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.numCoords, A.chart2, A.coord, rfl⟩
    · exact Or.inl rfl
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.numCoords, A.chart2, A.coordSet, A.coord, A.coordSetCard, A.hCoordMem14,
        A.kerEqCoordIdeal, rfl⟩
    · exact Or.inl ⟨rfl, F.not_mem⟩

def chooseClosedImmersionChart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : IsLocallyCoordinateSubspace p τ c) (hJacobian4 : HasLocalJacobianCharts p) :
    ClosedImmersionChart p τ I c :=
  (nonempty_closed_immersion_chart p τ I c hc hcodim hJacobian4).some

namespace ClosedImmersionChart

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev proj (C : ClosedImmersionChart p τ I c) : C.hValid5.coverScheme ⟶ X' :=
  C.hValid5.coverProjection

@[simp] theorem proj_eq_recursive_proj (C : ClosedImmersionChart p τ I c) :
    C.proj = C.hValid5.coverProjection := rfl

theorem is_affine_cover_of_affine_opens (C : ClosedImmersionChart p τ I c) : IsAffine C.hValid5.coverScheme :=
  CoordinateCoverResolution.CoordinateCoverData.is_affine_cover_of_affine_opens C.hValid5 C.hOpensAffine

instance instIsAffineCover (C : ClosedImmersionChart p τ I c) : IsAffine C.hValid5.coverScheme :=
  C.is_affine_cover_of_affine_opens

theorem quasi_compact_proj_comp (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  CoordinateCoverResolution.CoordinateCoverData.quasi_compact_cover_structure_map C.hValid5 C.hOpensAffine

instance instQuasiCompactProjComp (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  C.quasi_compact_proj_comp

theorem smooth_proj_comp (C : ClosedImmersionChart p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) := by
  have h : AlgebraicGeometry.Smooth C.hValid5.coverProjection :=
    CoordinateCoverResolution.CoordinateCoverData.smooth_cover_projection C.hValid5
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) C.hValid5.coverProjection p h
    inferInstance

instance instSmoothProjComp (C : ClosedImmersionChart p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) :=
  C.smooth_proj_comp

theorem locally_of_finite_type_proj_comp (C : ClosedImmersionChart p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := by
  have h1 : AlgebraicGeometry.LocallyOfFiniteType C.proj :=
    CoordinateCoverResolution.CoordinateCoverData.locally_finite_type_cover_projection C.hValid5
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.LocallyOfFiniteType) C.proj p h1
    inferInstance

instance instLocallyOfFiniteTypeProjComp (C : ClosedImmersionChart p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) :=
  C.locally_of_finite_type_proj_comp

theorem smooth_cartier_of_coordinate_dichotomy (C : ClosedImmersionChart p τ I c) :
    IsSmoothEffectiveCartierDivisor (C.proj ≫ p) C.hValid5.coverCoordinateIdeal :=
  CoordinateCoverResolution.CoordinateCoverData.smooth_cartier_of_coordinate_dichotomy C.hValid5 C.hLocalChartCover C.existsChart

theorem surjective_proj2 (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.Surjective C.proj :=
  CoordinateCoverResolution.CoordinateCoverData.surjective_cover_projection C.hValid5 C.covers

abbrev pullbackScheme (C : ClosedImmersionChart p τ I c) : Scheme.{u} :=
  Limits.pullback τ C.proj

abbrev pullbackImmersion (C : ClosedImmersionChart p τ I c) : C.pullbackScheme ⟶ C.hValid5.coverScheme :=
  Limits.pullback.snd τ C.proj

abbrev pullbackProjection (C : ClosedImmersionChart p τ I c) : C.pullbackScheme ⟶ X :=
  Limits.pullback.fst τ C.proj

theorem pullback_square (C : ClosedImmersionChart p τ I c) :
    IsPullback C.pullbackProjection C.pullbackImmersion τ C.proj :=
  IsPullback.of_hasPullback τ C.proj

theorem is_closed_immersion_pullback (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.pullbackImmersion := by
  have h : IsClosedImmersion τ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.IsClosedImmersion) C.pullback_square h

instance instIsClosedImmersionPullback (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.pullbackImmersion :=
  C.is_closed_immersion_pullback

theorem flat_pullback_projection (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.Flat C.pullbackProjection := by
  have h : AlgebraicGeometry.Flat C.proj :=
    CoordinateCoverResolution.CoordinateCoverData.flat_cover_projection C.hValid5
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) C.pullback_square.flip h

instance instFlatPullbackProjection (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.Flat C.pullbackProjection :=
  C.flat_pullback_projection

theorem smooth_pullback_projection (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.Smooth C.pullbackProjection := by
  have h : AlgebraicGeometry.Smooth C.proj :=
    CoordinateCoverResolution.CoordinateCoverData.smooth_cover_projection C.hValid5
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) C.pullback_square.flip h

instance instSmoothPullbackProjection (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.Smooth C.pullbackProjection :=
  C.smooth_pullback_projection

theorem surjective_pullback_projection (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.Surjective C.pullbackProjection := by
  have h : AlgebraicGeometry.Surjective C.proj := C.surjective_proj2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) C.pullback_square.flip h

instance instSurjectivePullbackProjection (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.Surjective C.pullbackProjection :=
  C.surjective_pullback_projection

theorem ker_pullback_immersion_eq_comap (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.pullbackImmersion = τ.ker.comap C.proj := by
  have hq : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hq' : AlgebraicGeometry.QuasiCompact C.pullbackImmersion :=
    quasi_compact_of_pullback C.pullback_square
  have hf : AlgebraicGeometry.Flat C.proj :=
    CoordinateCoverResolution.CoordinateCoverData.flat_cover_projection C.hValid5
  exact ker_eq_comap_of_flat_pullback C.pullback_square

theorem exists_factor_through_divisor (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    ∃ f : C.pullbackScheme ⟶ C.hValid5.coverCoordinateIdeal.subscheme,
      f ≫ C.hValid5.coverCoordinateIdeal.subschemeι = C.pullbackImmersion := by
  have hle : C.hValid5.coverCoordinateIdeal ≤ Scheme.Hom.ker C.pullbackImmersion := by
    have hKerEq14 : Scheme.Hom.ker C.pullbackImmersion
        = (Scheme.Hom.ker τ).comap C.hValid5.coverProjection := C.ker_pullback_immersion_eq_comap
    rw [hKerEq14]
    refine CoordinateCoverResolution.CoordinateCoverData.ideal_le_of_component_comap_le C.hValid5 ?_
    intro i
    have e1 : C.hValid5.coverCoordinateIdeal.comap (C.hValid5.componentInclusion i)
        = C.hValid5.ideals3 i :=
      CoordinateCoverResolution.CoordinateCoverData.comap_cover_coordinate_ideal C.hValid5 i
    have e2 : ((Scheme.Hom.ker τ).comap C.hValid5.coverProjection).comap
          (C.hValid5.componentInclusion i)
        = restrictIdeal2 (Scheme.Hom.ker τ) (C.hValid5.opens i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        CoordinateCoverResolution.CoordinateCoverData.component_inclusion_comp_projection, restrict_ideal_eq_comap]
    rw [e1, e2]
    rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, hjMem12, hCoordIdeal, hloc⟩
    · exact le_of_eq (htop.trans (restrict_ker_eq_top_of_disjoint τ _ hnot).symm)
    · rw [hloc, hCoordIdeal]
      exact ch.coordinate_ideal_mono (Finset.singleton_subset_iff.mpr hjMem12)
  have hle' : Scheme.Hom.ker C.hValid5.coverCoordinateIdeal.subschemeι
      ≤ Scheme.Hom.ker C.pullbackImmersion := by
    rwa [Scheme.IdealSheafData.ker_subschemeι]
  exact ⟨IsClosedImmersion.lift C.hValid5.coverCoordinateIdeal.subschemeι C.pullbackImmersion hle',
    IsClosedImmersion.lift_fac C.hValid5.coverCoordinateIdeal.subschemeι C.pullbackImmersion hle'⟩

def divisorImmersion (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    C.pullbackScheme ⟶ C.hValid5.coverCoordinateIdeal.subscheme :=
  (C.exists_factor_through_divisor).choose

theorem divisor_immersion_comp_inclusion (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    C.divisorImmersion ≫ C.hValid5.coverCoordinateIdeal.subschemeι = C.pullbackImmersion :=
  (C.exists_factor_through_divisor).choose_spec

theorem divisor_immersion_comp_inclusion_assoc2 (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ]
    {Z : Scheme.{u}} (h : C.hValid5.coverScheme ⟶ Z) :
    C.divisorImmersion ≫ C.hValid5.coverCoordinateIdeal.subschemeι ≫ h = C.pullbackImmersion ≫ h := by
  rw [← Category.assoc, C.divisor_immersion_comp_inclusion]

private theorem closed_divisor_immersion_comp (C : ClosedImmersionChart p τ I c)
    [IsClosedImmersion τ] :
    IsClosedImmersion (C.divisorImmersion ≫ C.hValid5.coverCoordinateIdeal.subschemeι) := by
  rw [C.divisor_immersion_comp_inclusion]
  infer_instance

theorem is_closed_immersion_divisor_map (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.divisorImmersion := by
  have := closed_divisor_immersion_comp C
  exact AlgebraicGeometry.IsClosedImmersion.of_comp C.divisorImmersion
    C.hValid5.coverCoordinateIdeal.subschemeι

instance instIsClosedImmersionDivisorMap (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.divisorImmersion :=
  C.is_closed_immersion_divisor_map

def ambientCoverIdeal (C : ClosedImmersionChart p τ I c) : C.hValid5.coverScheme.IdealSheafData :=
  (pushforwardIdeal τ I).comap C.proj

theorem ambient_cover_ideal_eq_comap (C : ClosedImmersionChart p τ I c) :
    C.ambientCoverIdeal = (pushforwardIdeal τ I).comap C.proj := rfl

def divisorIdeal (C : ClosedImmersionChart p τ I c) :
    C.hValid5.coverCoordinateIdeal.subscheme.IdealSheafData :=
  C.ambientCoverIdeal.comap C.hValid5.coverCoordinateIdeal.subschemeι

theorem divisor_ideal_eq_comap (C : ClosedImmersionChart p τ I c) :
    C.divisorIdeal = C.ambientCoverIdeal.comap C.hValid5.coverCoordinateIdeal.subschemeι := rfl

private theorem local_coordinate_ideal_le_restrict_ker (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ]
    (i : C.hValid5.idx) :
    C.hValid5.ideals3 i ≤ restrictIdeal2 (Scheme.Hom.ker τ) (C.hValid5.opens i) := by
  rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, hjMem12, hKerEq14, hloc⟩
  · have h1 := restrict_ker_eq_top_of_disjoint τ (C.hValid5.opens i) hnot
    rw [htop]
    exact h1.ge
  · rw [hloc, hKerEq14]
    exact ch.coordinate_ideal_mono (Finset.singleton_subset_iff.mpr hjMem12)

private theorem cover_coordinate_ideal_le_comap_ker (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    C.hValid5.coverCoordinateIdeal ≤ (Scheme.Hom.ker τ).comap C.hValid5.coverProjection := by
  refine CoordinateCoverResolution.CoordinateCoverData.ideal_le_of_component_comap_le C.hValid5 ?_
  intro i
  rw [CoordinateCoverResolution.CoordinateCoverData.comap_cover_coordinate_ideal,
    ← Scheme.IdealSheafData.comap_comp,
    CoordinateCoverResolution.CoordinateCoverData.component_inclusion_comp_projection]
  exact local_coordinate_ideal_le_restrict_ker C i

theorem ambient_cover_ideal_eq_pushforward (C : ClosedImmersionChart p τ I c)
    [IsClosedImmersion τ] :
    C.ambientCoverIdeal = pushforwardIdeal C.hValid5.coverCoordinateIdeal.subschemeι C.divisorIdeal := by
  have hG : Scheme.Hom.ker C.hValid5.coverCoordinateIdeal.subschemeι = C.hValid5.coverCoordinateIdeal := by
    simp
  have hle : Scheme.Hom.ker C.hValid5.coverCoordinateIdeal.subschemeι ≤ C.ambientCoverIdeal := by
    rw [hG, C.ambient_cover_ideal_eq_comap]
    exact le_trans (cover_coordinate_ideal_le_comap_ker C)
      (Scheme.IdealSheafData.comap_mono C.proj (ker_le_map τ I))
  have h2 := ker_subscheme_comp_of_comap C.hValid5.coverCoordinateIdeal.subschemeι C.ambientCoverIdeal hle
    C.divisorIdeal C.divisor_ideal_eq_comap
  exact h2.symm

theorem divisor_ideal_eq_pushforward (C : ClosedImmersionChart p τ I c)
    [IsClosedImmersion τ] :
    C.divisorIdeal = pushforwardIdeal C.divisorImmersion (I.comap C.pullbackProjection) := by
  have hqc : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hFlatProj : AlgebraicGeometry.Flat C.proj :=
    CoordinateCoverResolution.CoordinateCoverData.flat_cover_projection C.hValid5
  have h1 : (pushforwardIdeal τ I).comap C.proj
      = pushforwardIdeal C.pullbackImmersion (I.comap C.pullbackProjection) :=
    comap_map_of_flat_pullback C.pullback_square I
  have h2 : pushforwardIdeal C.pullbackImmersion (I.comap C.pullbackProjection)
      = pushforwardIdeal C.hValid5.coverCoordinateIdeal.subschemeι
          (pushforwardIdeal C.divisorImmersion (I.comap C.pullbackProjection)) := by
    have h := Scheme.IdealSheafData.map_comp (I.comap C.pullbackProjection) C.divisorImmersion
      C.hValid5.coverCoordinateIdeal.subschemeι
    rw [C.divisor_immersion_comp_inclusion] at h
    exact h
  have h3 : (pushforwardIdeal C.hValid5.coverCoordinateIdeal.subschemeι
        (pushforwardIdeal C.divisorImmersion (I.comap C.pullbackProjection))).comap
        C.hValid5.coverCoordinateIdeal.subschemeι
      = pushforwardIdeal C.divisorImmersion (I.comap C.pullbackProjection) :=
    comap_map_of_closed_immersion
      C.hValid5.coverCoordinateIdeal.subschemeι (pushforwardIdeal C.divisorImmersion (I.comap C.pullbackProjection))
  rw [C.divisor_ideal_eq_comap, C.ambient_cover_ideal_eq_comap, h1, h2, h3]

end ClosedImmersionChart

end SchemeGeometry

end
