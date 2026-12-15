/- Reading edition
Combines adapted hypersurface comparison and boundary compatibility to identify the
coefficient cover resolution at multiplicity one with the pullback of a resolution using a
singleton boundary.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCartierDivisorCoordinateCharts
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.C.CoefficientCoverProjectionSurjectivity
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.A.AdaptedHypersurfaceChoiceIndependence
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverResolutionProperties
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.A.AdaptedHypersurfacesAlongBlowups
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem coefficient_ideal_of_mult_one (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (pp : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth pp]
    [AlgebraicGeometry.LocallyOfFiniteType pp] (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    coefficientIdeal k pp I m = I := by
  subst hm
  exact coefficientIdeal_one k pp I

private theorem resolution_problem_mk_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    ResolutionProblem.mk k X p I m E = ResolutionProblem.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

private theorem trivial_marked_proj_comp (S : ResolutionProblem.{u}) :
    (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).proj
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length ≫ S.structureMap2
      = S.structureMap2 :=
  Category.id_comp S.structureMap2

private theorem trivial_auxiliary_structure_map (S : ResolutionProblem.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).proj
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length ≫ S.structureMap2))
    (extra : List ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).obj
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary) hft
      extra keep).structureMap2 = S.structureMap2 := by
  rw [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map]
  exact trivial_marked_proj_comp S

private theorem trivial_auxiliary_ideal_of_mult_one (S : ResolutionProblem.{u}) (hcz : CharZero S.base)
    (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).proj
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length ≫ S.structureMap2))
    (hSmooth31 : AlgebraicGeometry.Smooth
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).proj
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length ≫ S.structureMap2))
    (extra : List ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).obj
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary) hft
      extra keep).ideal = S.ideal := by
  have := hcz
  have := hft
  have := hSmooth31
  rw [CoordinateCoverRecursion.auxiliary_problem_ideal]
  exact Eq.trans
    (coefficient_ideal_of_mult_one S.base
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).proj
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length ≫ S.structureMap2)
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).ideal
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length) S.mult h1)
    (trivialMarkedData_ideal S.structureMap2 S.ideal S.mult S.boundary
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length)

private theorem trivial_auxiliary_mult_one (S : ResolutionProblem.{u}) (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).proj
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length ≫ S.structureMap2))
    (extra : List ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).obj
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary) hft
      extra keep).mult = 1 := by
  rw [CoordinateCoverResolutionEquations.auxiliary_problem_mult, h1]
  exact coefficient_weight_one

private theorem trivial_auxiliary_boundary_full (S : ResolutionProblem.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).proj
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length ≫ S.structureMap2))
    (extra : List ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).obj
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length).IdealSheafData) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary) hft
      extra S.boundary.length).boundary = extra := by
  have hB : (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).boundary
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length = S.boundary :=
    trivialMarkedData_boundary S.structureMap2 S.ideal S.mult S.boundary
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length
  have hDropBoundary : List.drop S.boundary.length
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).boundary
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length) = [] := by
    rw [hB]
    simp
  rw [CoordinateCoverResolutionEquations.auxiliary_problem_boundary, hDropBoundary]
  exact List.append_nil extra

private theorem trivial_append_sequence_iso {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : MarkedBlowupSequenceData
      ((trivialMarkedData p I m E).proj (trivialMarkedData p I m E).toBlowupSequenceData.length ≫ p)
      ((trivialMarkedData p I m E).ideal (trivialMarkedData p I m E).toBlowupSequenceData.length) m
      ((trivialMarkedData p I m E).boundary (trivialMarkedData p I m E).toBlowupSequenceData.length))
    (hinv : IsoTransportAxioms.{u}) :
    ((trivialMarkedData p I m E).append4 t hinv).toBlowupSequence.IsSequenceIso t.toBlowupSequence := by
  have hInvariant := MarkedBlowupSequenceData.trivialMarked_append_is_sequence_iso p I m E t hinv
  have e1 := MarkedBlowupSequenceData.toPrincipalization_tower ((trivialMarkedData p I m E).append4 t hinv)
  have e2 := MarkedBlowupSequenceData.toPrincipalization_tower t
  rw [e1, e2] at hInvariant
  exact hInvariant

private theorem deriv_ideal_top_of_order_le_one (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData)
    (hSplit23 : ∀ x : ↥P, orderAt A x ≤ ((1 : ℕ) : ℕ∞)) :
    derivIdealSheaf k p A = ⊤ := by
  have hempty : orderLocus A 2 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2 : ((2 : ℕ) : ℕ∞) ≤ orderAt A x := (mem_order_locus_iff A 2 x).1 hx
    have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_trans h2 (hSplit23 x)
    have hTwoLeOne : (2 : ℕ) ≤ 1 := by exact_mod_cast h21
    omega
  have h := order_locus_iterated_deriv_eq k p A (r := 1) (m := 2) (by norm_num)
  rw [hempty] at h
  have h1 : orderLocus (iteratedDerivIdealSheaf k p 1 A) 1 = ∅ := h
  have hDefEq : derivIdealSheaf k p A = iteratedDerivIdealSheaf k p 1 A := rfl
  rw [hDefEq]
  refine (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy1 : y ∈ orderLocus (iteratedDerivIdealSheaf k p 1 A) 1 :=
    (mem_order_locus_one_iff _ y).2 hy
  rw [h1] at hy1
  exact hy1

private theorem penultimate_containment_of_mult_one (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : m = 1)
    (hSplit23 : ∀ x : ↥P, orderAt A x ≤ ((1 : ℕ) : ℕ∞)) :
    PenultimateProductContainment k p A m := by
  subst hm
  unfold SchemeGeometry.PenultimateProductContainment
  rw [deriv_ideal_top_of_order_le_one k p A hSplit23]
  have hPenultEq : penultimateIdeal k p A 1 = A := rfl
  rw [hPenultEq]
  simp

private theorem coordinate_ideal_comp_chart {X Y : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart p U n)
    (φ : (V : Scheme.{u}) ⟶ (U : Scheme.{u}))
    (hcs : (φ ≫ c.map) ≫ affineSpaceProjection2 k n = V.ι ≫ q)
    (he : AlgebraicGeometry.Etale (φ ≫ c.map)) (S : Finset (Fin n)) :
    (⟨φ ≫ c.map, hcs, he⟩ : EtaleCoordinateChart q V n).coordinateIdeal S = (c.coordinateIdeal S).comap φ := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  show (coordinateSubspaceIdeal k n S).comap (φ ≫ c.map)
      = ((coordinateSubspaceIdeal k n S).comap c.map).comap φ
  rw [Scheme.IdealSheafData.comap_comp]

theorem adapted_one_of_local_coord_le {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A D : P.IdealSheafData)
    (hLocalCoords3 : ∀ x : ↥P, x ∈ D.support →
      ∃ (U : P.Opens) (n : ℕ) (c : EtaleCoordinateChart p U n) (j : Fin n),
        x ∈ U ∧ restrictIdeal2 D U = c.coordinateIdeal ({j} : Finset (Fin n)))
    (hDA : D ≤ A) :
    IsAdaptedHypersurface k p A 1 D := by
  intro x
  by_cases hx : x ∈ D.support
  · obtain ⟨U, n, c, j, hxU, hCoordEq31⟩ := hLocalCoords3 x hx
    obtain ⟨V, hAffineBasic2, hxV, hVU⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧ V ≤ U :=
      exists_isAffineOpen_mem_and_subset hxU
    refine ⟨V, hAffineBasic2, hxV, Or.inr ⟨n, c.restrict2 hVU, j, ?_, ?_⟩⟩
    · exact restrict_coordinate_ideal_of_le hVU c D ({j} : Finset (Fin n)) hCoordEq31
    · rw [is_adapted_coordinate_one_iff,
        ← restrict_coordinate_ideal_of_le hVU c D ({j} : Finset (Fin n)) hCoordEq31,
        restrict_ideal_eq_comap, restrict_ideal_eq_comap]
      exact Scheme.IdealSheafData.comap_mono _ hDA
  · have hclosed : IsClosed ((D.support : Set ↥P)) := D.support.isClosed
    obtain ⟨V, hAffineBasic2, hxV, hVW⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧
          V ≤ (⟨((D.support : Set ↥P))ᶜ, hclosed.isOpen_compl⟩ : P.Opens) :=
      exists_isAffineOpen_mem_and_subset hx
    have hdisj : Disjoint ((D.support : Set ↥P)) ((V : Set ↥P)) := by
      rw [Set.disjoint_right]
      intro y hyV hySupport2
      exact (hVW hyV) hySupport2
    have htop : restrictIdeal2 D V = ⊤ :=
      (SchemeGeometry.restrict_ideal_eq_top_iff _ _).mpr
        (fun y hyV hySupport2 => Set.disjoint_left.mp hdisj hySupport2 hyV)
    refine ⟨V, hAffineBasic2, hxV, Or.inl ⟨?_, htop⟩⟩
    rw [Set.disjoint_left]
    intro y hy hyV
    have h1 : y ∈ D.support :=
      (one_le_order_at_iff_mem_support D y).1
        (le_trans ((one_le_order_at_iff_mem_support A y).2 ((mem_order_locus_one_iff A y).1 hy))
          (order_at_antitone hDA y))
    exact (Set.disjoint_left.mp hdisj h1) hyV

theorem IsAdaptedHypersurface.comap_one_of_locally_open_immersion {k : Type u} [Field k] [CharZero k]
    {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A H : P.IdealSheafData}
    (hH : IsAdaptedHypersurface k p A 1 H) (g : P' ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (hg : CoordinateCoverStage.IsLocallyOpenImmersion g) :
    IsAdaptedHypersurface k (g ≫ p) (A.comap g) 1 (H.comap g) := by
  have : AlgebraicGeometry.Smooth (g ≫ p) := inferInstance
  intro x'
  obtain ⟨U₀, hxU0, hU0OpenImm⟩ := hg x'
  have := hU0OpenImm
  obtain ⟨U, _, hxU, hUProp2⟩ := hH (g.base x')
  have hxMemPreimage : x' ∈ (g ⁻¹ᵁ U) := hxU
  obtain ⟨V, hAffineBasic2, hxV, hVW⟩ :
      ∃ V : P'.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x' ∈ V ∧ V ≤ U₀ ⊓ (g ⁻¹ᵁ U) :=
    exists_isAffineOpen_mem_and_subset (⟨hxU0, hxMemPreimage⟩ : x' ∈ U₀ ⊓ (g ⁻¹ᵁ U))
  have hVLeUZero : V ≤ U₀ := le_trans hVW inf_le_left
  have hVLeU : V ≤ (g ⁻¹ᵁ U) := le_trans hVW inf_le_right
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = P'.homOfLE hVLeU ≫ (g ∣_ U) := ⟨_, rfl⟩
  have hfac : V.ι ≫ g = φ ≫ U.ι := by
    rw [hφ, Category.assoc, morphismRestrict_ι, ← Category.assoc, P'.homOfLE_ι]
  have hCompositeOpenImmersion : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ g) := by
    have hrw : V.ι ≫ g = P'.homOfLE hVLeUZero ≫ (U₀.ι ≫ g) := by
      rw [← Category.assoc, P'.homOfLE_ι]
    rw [hrw]
    infer_instance
  have : AlgebraicGeometry.IsOpenImmersion (φ ≫ U.ι) := by
    rw [← hfac]
    exact hCompositeOpenImmersion
  have : AlgebraicGeometry.IsOpenImmersion φ :=
    AlgebraicGeometry.IsOpenImmersion.of_comp φ U.ι
  have : AlgebraicGeometry.Etale φ := inferInstance
  have hComapSections : ∀ J : P.IdealSheafData,
      restrictIdeal2 (J.comap g) V = (restrictIdeal2 J U).comap φ := by
    intro J
    rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨V, hAffineBasic2, hxV, ?_⟩
  rcases hUProp2 with ⟨hdisj, htop⟩ | ⟨n, c, j, hCoordEq31, hPenultEq⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [order_locus_comap_smooth k p g A 1, Set.disjoint_left]
      intro y hy hyV
      exact (Set.disjoint_left.mp hdisj hy) (hVLeU hyV)
    · rw [hComapSections H, htop]
      simp
  · have := c.etale2
    have hcs : (φ ≫ c.map) ≫ affineSpaceProjection2 k n = V.ι ≫ (g ≫ p) := by
      rw [Category.assoc, c.map_comp2, ← Category.assoc, ← hfac, Category.assoc]
    have he : AlgebraicGeometry.Etale (φ ≫ c.map) := inferInstance
    refine Or.inr ⟨n, ⟨φ ≫ c.map, hcs, he⟩, j, ?_, ?_⟩
    · rw [hComapSections H, hCoordEq31, coordinate_ideal_comp_chart c φ hcs he]
    · rw [is_adapted_coordinate_one_iff, coordinate_ideal_comp_chart c φ hcs he, hComapSections A]
      exact Scheme.IdealSheafData.comap_mono _ ((is_adapted_coordinate_one_iff k p A c j).1 hPenultEq)

private theorem trivial_auxiliary_differential_power (hCoverCenter : CoverCenterHypotheses.{u})
    (S : ResolutionProblem.{u}) (hStandard7 : S.Valid3)
    (hSplit23 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).proj
        (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length ≫ S.structureMap2))
    (L : List ((trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).obj
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) (D : ResolutionProblem.{u})
    (hDataEq3 : CoordinateCoverResolutionEquations.auxiliaryProblem S
      (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary) hft L keep = D)
    (hStandard12 : D.Valid3) :
    ∀ hLFT : AlgebraicGeometry.LocallyOfFiniteType D.structureMap2, D.DifferentialPowerCondition hLFT := by
  subst hDataEq3
  intro hLFT
  exact CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hStandard7 hStandard7.one_le_mult hSplit23
    (trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary) hft L keep hStandard12

private theorem singleton_adapted_sequence_iso (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (alg2 B : ResolutionAlgorithm.{u})
    (hSpecialization3 : BoundaryPrefixCompatibility P 0 alg2 B) (S : ResolutionProblem.{u})
    [CharZero S.base] [AlgebraicGeometry.Smooth S.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2]
    (hStandard7 : S.Valid3) (hP : P S.dim)
    (hSplit23 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hm1 : S.mult = 1) (H₁ H₂ : S.scheme.IdealSheafData) (hBoundary10 : S.boundary = [H₁])
    (hD : ∀ hLFT : AlgebraicGeometry.LocallyOfFiniteType S.structureMap2, S.DifferentialPowerCondition hLFT)
    (hV₂ : (S.withBoundary [H₂]).Valid3)
    (hH₁ : IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H₁)
    (hH₂ : IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H₂) :
    (alg2 S).toBlowupSequence2.IsSequenceIso (alg2 (S.withBoundary [H₂])).toBlowupSequence2 := by
  have hSmoothOfFt : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      PenultimateProductContainment S.base S.structureMap2 S.ideal S.mult := by
    intro _i
    refine penultimate_containment_of_mult_one S.base S.structureMap2 S.ideal S.mult hm1 ?_
    intro x
    have hx := hSplit23 x
    rw [hm1] at hx
    exact hx
  exact HypersurfaceIndependence.resolution_iso_of_adapted_hypersurfaces hSmoothEtale P hmono alg2 B hSpecialization3 S hStandard7 hP hSplit23 hD hSmoothOfFt
    [] H₁ H₂ hBoundary10 hV₂ (by intro _i; exact hH₁) (by intro _i; exact hH₂)

namespace CoordinateCoverResolutionEquations

private theorem coefficient_pullback_one_aux (hCoverCenter : CoverCenterHypotheses.{u})
    (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T)
    (hBoundary10 : T.boundary = []) (hMult : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IsAdaptedHypersurface T.base T.structureMap2 T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).Valid3)
    (s : MarkedBlowupSequenceData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
      (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
    (hs : s = trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
      (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      (s.proj s.length ≫ (coefficientCoverProblem T h.valid).structureMap2))
    (hVc : (auxiliaryProblem (coefficientCoverProblem T h.valid) s hft
      [CoordinateCoverResolution.finalTransform s (coefficientCoverCoordinateIdeal T h.valid)]
      (coefficientCoverProblem T h.valid).boundary.length).Valid3)
    (hMarkedAdmissible : (BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryProblem (coefficientCoverProblem T h.valid) s hft
        [CoordinateCoverResolution.finalTransform s (coefficientCoverCoordinateIdeal T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length)).toBlowupSequence2).MarkedAdmissible
      (s.proj s.length ≫ (coefficientCoverProblem T h.valid).structureMap2) (s.ideal s.length)
      (coefficientCoverProblem T h.valid).mult (s.boundary s.length))
    (heq : resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)
      = s.append4 ((BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryProblem (coefficientCoverProblem T h.valid) s hft
          [CoordinateCoverResolution.finalTransform s (coefficientCoverCoordinateIdeal T h.valid)]
          (coefficientCoverProblem T h.valid).boundary.length)).toBlowupSequence2).toMarked
        (s.proj s.length ≫ (coefficientCoverProblem T h.valid).structureMap2) (s.ideal s.length)
        (coefficientCoverProblem T h.valid).mult (s.boundary s.length) hMarkedAdmissible) hinv) :
    IsSequencePullback (coefficientCoverProjection T h.valid)
      (resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).toBlowupSequence
      (A 0 (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSequence2 := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  subst hs
  have := hft
  have hDerivedStandard : (coefficientCoverProblem T h.valid).Valid3 :=
    BoundarySeparation.coefficient_cover_problem_standard hCoverCenter P T h
  have hDerivedFiniteType : AlgebraicGeometry.LocallyOfFiniteType (coefficientCoverProblem T h.valid).structureMap2 :=
    hDerivedStandard.locallyOfFiniteType
  have hCoeffSmooth : AlgebraicGeometry.Smooth (coefficientCoverProblem T h.valid).structureMap2 := hDerivedStandard.smooth
  have hDerivedCharZero : CharZero (coefficientCoverProblem T h.valid).base := hDerivedStandard.charZero
  have hPullbackCharZero : CharZero
      ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
        (coefficientCoverProjection T h.valid)).base := h.valid.charZero
  have hPullbackSmooth : AlgebraicGeometry.Smooth
      ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
        (coefficientCoverProjection T h.valid)).structureMap2 := hDerivedStandard.smooth
  have hPullbackFiniteType2 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
        (coefficientCoverProjection T h.valid)).structureMap2 := hDerivedStandard.locallyOfFiniteType
  have hDerivedAux := BoundarySeparation.coefficient_cover_order_bound2 hCoverCenter P T h
  have hSmooth31 : AlgebraicGeometry.Smooth
      ((trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).proj
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length ≫
        (coefficientCoverProblem T h.valid).structureMap2) :=
    BoundarySeparation.smooth_proj_comp hCoverCenter (coefficientCoverProblem T h.valid) hDerivedStandard
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length le_rfl
  have := hSmooth31
  have hAuxIdealEq : problemCoefficientIdeal T h.valid = T.ideal :=
    coefficient_ideal_of_mult_one T.base T.structureMap2 T.ideal T.mult hMult
  have hDerivedMultOne : (coefficientCoverProblem T h.valid).mult = 1 := by
    rw [coefficient_cover_problem_mult]
    show SchemeGeometry.coefficientWeight2 T.mult = 1
    rw [hMult]
    exact coefficient_weight_one
  have hDerivedIdealComap : (coefficientCoverProblem T h.valid).ideal = T.ideal.comap (coefficientCoverProjection T h.valid) := by
    rw [coefficient_cover_problem_ideal, hAuxIdealEq]
  have hqc : AlgebraicGeometry.QuasiCompact (coefficientCoverProblem T h.valid).structureMap2 :=
    hDerivedStandard.valid6
  have hsurj : AlgebraicGeometry.Surjective (coefficientCoverProjection T h.valid) :=
    coefficient_cover_projection_surjective T h.valid (hCoverCenter.standardGeometry T h.valid h.order_bound)
  have hStructureFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      ((trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).proj
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).length ≫ T.structureMap2) := by
    have hx : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 :=
      h.valid.locallyOfFiniteType
    rw [trivial_marked_proj_comp T]
    exact hx
  have hTrivialProjSmooth : AlgebraicGeometry.Smooth
      ((trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).proj
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).length ≫ T.structureMap2) := by
    have hx : AlgebraicGeometry.Smooth T.structureMap2 := h.valid.smooth
    rw [trivial_marked_proj_comp T]
    exact hx
  have hDropZeroBoundary : List.drop 0
      ((trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).boundary
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).length) = [] :=
    (congrArg (List.drop 0)
        (trivialMarkedData_boundary T.structureMap2 T.ideal T.mult T.boundary
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).length)).trans
      ((congrArg (List.drop 0) hBoundary10).trans rfl)
  have hInitialModelAux : (auxiliaryProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hStructureFiniteType
      [AlgebraicGeometry.Scheme.Hom.ker e] 0).boundary
      = [AlgebraicGeometry.Scheme.Hom.ker e] := by
    rw [auxiliary_problem_boundary, hDropZeroBoundary]
    exact List.append_nil [AlgebraicGeometry.Scheme.Hom.ker e]
  have hInitialModelEq : auxiliaryProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hStructureFiniteType
      [AlgebraicGeometry.Scheme.Hom.ker e] 0
      = T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e] :=
    resolution_problem_mk_congr
      (trivial_auxiliary_structure_map T hStructureFiniteType [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      (trivial_auxiliary_ideal_of_mult_one T h.valid.charZero hMult hStructureFiniteType hTrivialProjSmooth
        [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      ((trivial_auxiliary_mult_one T hMult hStructureFiniteType
        [AlgebraicGeometry.Scheme.Hom.ker e] 0).trans hMult.symm)
      hInitialModelAux
  have hPowerAux := trivial_auxiliary_differential_power hCoverCenter T h.valid h.order_bound hStructureFiniteType
    [AlgebraicGeometry.Scheme.Hom.ker e] 0
    (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]) hInitialModelEq hV
  have hpb := HypersurfaceIndependence.etale_pullback_standard_and_sequence hSmoothEtale P hmono (A 0) B (hspec 0)
    (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]) hV h.dimProp h.order_bound hPowerAux
    (Nat.succ_pos 0) (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
    (coefficientCoverProjection T h.valid) (etale_coefficient_cover_projection T h.valid) hqc
    (coefficient_cover_problem_structure_map T h.valid).symm (fun x _ => hsurj.1 x)
  have hAuxEq : (auxiliaryProblem (coefficientCoverProblem T h.valid)
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)]
      (coefficientCoverProblem T h.valid).boundary.length).boundary
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)] :=
    trivial_auxiliary_boundary_full (coefficientCoverProblem T h.valid) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)]
  have hAuxProblemEq2 : auxiliaryProblem (coefficientCoverProblem T h.valid)
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)]
      (coefficientCoverProblem T h.valid).boundary.length
      = (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
          (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
          (coefficientCoverProjection T h.valid) :=
    resolution_problem_mk_congr
      (trivial_auxiliary_structure_map (coefficientCoverProblem T h.valid) hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length)
      ((trivial_auxiliary_ideal_of_mult_one (coefficientCoverProblem T h.valid) hDerivedCharZero hDerivedMultOne hft hSmooth31
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length).trans hDerivedIdealComap)
      ((trivial_auxiliary_mult_one (coefficientCoverProblem T h.valid) hDerivedMultOne hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length).trans hMult.symm)
      hAuxEq
  have hCoeffPower := trivial_auxiliary_differential_power hCoverCenter (coefficientCoverProblem T h.valid) hDerivedStandard
    hDerivedAux hft
    [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)]
    (coefficientCoverProblem T h.valid).boundary.length
    ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
      (coefficientCoverProjection T h.valid)) hAuxProblemEq2 hpb.1
  have hAuxEq2 : (auxiliaryProblem (coefficientCoverProblem T h.valid)
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary) hft
      [CoordinateCoverResolution.finalTransform
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
        (coefficientCoverCoordinateIdeal T h.valid)]
      (coefficientCoverProblem T h.valid).boundary.length).boundary
      = [CoordinateCoverResolution.finalTransform
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
        (coefficientCoverCoordinateIdeal T h.valid)] :=
    trivial_auxiliary_boundary_full (coefficientCoverProblem T h.valid) hft
      [CoordinateCoverResolution.finalTransform
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
        (coefficientCoverCoordinateIdeal T h.valid)]
  have hAuxProblemEq : auxiliaryProblem (coefficientCoverProblem T h.valid)
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary) hft
      [CoordinateCoverResolution.finalTransform
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
        (coefficientCoverCoordinateIdeal T h.valid)]
      (coefficientCoverProblem T h.valid).boundary.length
      = ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
          (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
          (coefficientCoverProjection T h.valid)).withBoundary
        [CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)] :=
    resolution_problem_mk_congr
      (trivial_auxiliary_structure_map (coefficientCoverProblem T h.valid) hft
        [CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length)
      ((trivial_auxiliary_ideal_of_mult_one (coefficientCoverProblem T h.valid) hDerivedCharZero hDerivedMultOne hft hSmooth31
        [CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length).trans hDerivedIdealComap)
      ((trivial_auxiliary_mult_one (coefficientCoverProblem T h.valid) hDerivedMultOne hft
        [CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length).trans hMult.symm)
      hAuxEq2
  have hV₂ : ((((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
        (coefficientCoverProjection T h.valid)).withBoundary
      [CoordinateCoverResolution.finalTransform
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
        (coefficientCoverCoordinateIdeal T h.valid)])).Valid3 := by
    rw [← hAuxProblemEq]
    exact hVc
  have hcmp : AlgebraicGeometry.LocallyOfFiniteType (coefficientCoverProjection T h.valid ≫ T.structureMap2) := by
    rw [← coefficient_cover_problem_structure_map T h.valid]
    exact hDerivedFiniteType
  have hAdapted : IsAdaptedHypersurface T.base T.structureMap2 T.ideal 1
      (AlgebraicGeometry.Scheme.Hom.ker e) := by
    have hx := hadm
    rw [hMult] at hx
    exact hx
  have hAdaptedCoeff := IsAdaptedHypersurface.comap_one_of_locally_open_immersion T.structureMap2 hAdapted
    (coefficientCoverProjection T h.valid) (CoefficientCoverGeometry.cover_projection_locally_open T h.valid)
  have hA1 : ∀ m : ℕ, m = 1 →
      @IsAdaptedHypersurface T.base _ (coefficientCoverProblem T h.valid).scheme
        (coefficientCoverProblem T h.valid).structureMap2 hDerivedFiniteType
        (T.ideal.comap (coefficientCoverProjection T h.valid)) m
        ((AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)) := by
    rintro m rfl
    exact @adapted_hypersurface_congr T.base _ (coefficientCoverProblem T h.valid).scheme
      (coefficientCoverProjection T h.valid ≫ T.structureMap2) (coefficientCoverProblem T h.valid).structureMap2 hcmp hDerivedFiniteType
      (T.ideal.comap (coefficientCoverProjection T h.valid)) (T.ideal.comap (coefficientCoverProjection T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)) 1
      (coefficient_cover_problem_structure_map T h.valid).symm rfl rfl hAdaptedCoeff
  have hbase := BoundarySeparation.coefficient_cover_coordinate_adapted hCoverCenter P T h
  have hAdaptedAll : ∀ m : ℕ, (coefficientCoverProblem T h.valid).mult = m →
      IsAdaptedHypersurface (coefficientCoverProblem T h.valid).base
        ((trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).proj
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length ≫
          (coefficientCoverProblem T h.valid).structureMap2)
        ((trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).ideal
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length) m
        (CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)) := by
    rintro m rfl
    exact adapted_hypersurface_transformAt hCoverCenter (coefficientCoverProblem T h.valid) hDerivedStandard hDerivedAux
      (coefficientCoverCoordinateIdeal T h.valid) hbase
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length le_rfl
  have hA2 : ∀ m : ℕ, m = 1 →
      @IsAdaptedHypersurface T.base _ (coefficientCoverProblem T h.valid).scheme
        (coefficientCoverProblem T h.valid).structureMap2 hDerivedFiniteType
        (T.ideal.comap (coefficientCoverProjection T h.valid)) m
        (CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)) := by
    rintro m rfl
    exact @adapted_hypersurface_congr T.base _ (coefficientCoverProblem T h.valid).scheme
      ((trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).proj
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length ≫
        (coefficientCoverProblem T h.valid).structureMap2)
      (coefficientCoverProblem T h.valid).structureMap2 hft hDerivedFiniteType
      ((trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).ideal
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length)
      (T.ideal.comap (coefficientCoverProjection T h.valid))
      (CoordinateCoverResolution.finalTransform
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
        (coefficientCoverCoordinateIdeal T h.valid))
      (CoordinateCoverResolution.finalTransform
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
        (coefficientCoverCoordinateIdeal T h.valid)) 1
      (trivial_marked_proj_comp (coefficientCoverProblem T h.valid))
      ((trivialMarkedData_ideal (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length).trans
        hDerivedIdealComap)
      rfl (hAdaptedAll 1 hDerivedMultOne)
  have hPullbackP : P ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
      (coefficientCoverProjection T h.valid)).dim :=
    hmono _ _ (hCoverCenter.coefficient_cover_dim_le T h.valid) h.dimProp
  have hPullbackPoint : ∀ x : ↥(((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
      (coefficientCoverProjection T h.valid)).scheme),
      orderAt (((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
        (coefficientCoverProjection T h.valid)).ideal) x ≤
      (((((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
        (coefficientCoverProjection T h.valid)).mult) : ℕ) : ℕ∞) := by
    intro x
    show orderAt (T.ideal.comap (coefficientCoverProjection T h.valid)) x ≤ ((T.mult : ℕ) : ℕ∞)
    rw [order_at_comap_smooth T.base T.structureMap2 (coefficientCoverProjection T h.valid) T.ideal x]
    exact h.order_bound _
  have hPullbackEq2 : (((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
      (coefficientCoverProjection T h.valid)).mult) = 1 := hMult
  have hPullbackEq : (((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
      (coefficientCoverProjection T h.valid)).boundary)
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid)] := rfl
  have hInitialSpec2 := singleton_adapted_sequence_iso hSmoothEtale P hmono (A 0) B (hspec 0)
    ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProjection T h.valid))
    hpb.1 hPullbackP hPullbackPoint hPullbackEq2
    ((AlgebraicGeometry.Scheme.Hom.ker e).comap (coefficientCoverProjection T h.valid))
    (CoordinateCoverResolution.finalTransform
      (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
        (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
      (coefficientCoverCoordinateIdeal T h.valid))
    hPullbackEq hCoeffPower hV₂ (hA1 T.mult hMult) (hA2 T.mult hMult)
  have hAuxStruct : (resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).toBlowupSequence.IsSequenceIso
      (A 0 (auxiliaryProblem (coefficientCoverProblem T h.valid)
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary) hft
        [CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length)).toBlowupSequence2 := by
    rw [heq]
    refine BlowupSequence2.IsSequenceIso.trans
      (trivial_append_sequence_iso (coefficientCoverProblem T h.valid).structureMap2
        (coefficientCoverProblem T h.valid).ideal (coefficientCoverProblem T h.valid).mult
        (coefficientCoverProblem T h.valid).boundary
        ((BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryProblem (coefficientCoverProblem T h.valid)
            (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
              (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary) hft
            [CoordinateCoverResolution.finalTransform
              (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
                (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
              (coefficientCoverCoordinateIdeal T h.valid)]
            (coefficientCoverProblem T h.valid).boundary.length)).toBlowupSequence2).toMarked
          ((trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
              (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).proj
            (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
              (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length ≫
            (coefficientCoverProblem T h.valid).structureMap2)
          ((trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
              (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).ideal
            (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
              (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length)
          (coefficientCoverProblem T h.valid).mult
          ((trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
              (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).boundary
            (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
              (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary).length) hMarkedAdmissible)
        hinv) ?_
    exact BlowupSequenceData.to_of_blowup_sequence_iso _
  have hHEq : HEq ((A 0 (auxiliaryProblem (coefficientCoverProblem T h.valid)
        (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary) hft
        [CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)]
        (coefficientCoverProblem T h.valid).boundary.length)).toBlowupSequence2)
      ((A 0 (((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
          (coefficientCoverProblem T h.valid).scheme (coefficientCoverProblem T h.valid).structureMap2
          (coefficientCoverProjection T h.valid)).withBoundary
        [CoordinateCoverResolution.finalTransform
          (trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
            (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary)
          (coefficientCoverCoordinateIdeal T h.valid)])).toBlowupSequence2) := by
    rw [hAuxProblemEq]
  have hcast := eq_of_heq hHEq
  rw [hcast] at hAuxStruct
  exact hpb.2.of_source_iso (hInitialSpec2.trans hAuxStruct.symm)

theorem coefficient_pullback_one_of_adapted
    (hCoverCenter : CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T)
    (hBoundary10 : T.boundary = []) (hMult : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IsAdaptedHypersurface T.base T.structureMap2 T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).Valid3) :
    IsSequencePullback (coefficientCoverProjection T h.valid)
      (resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).toBlowupSequence
      (A 0 (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSequence2 := by
  have hBoundaryNil : (coefficientCoverProblem T h.valid).boundary = [] :=
    (coefficient_cover_problem_boundary T h.valid).trans
      ((congrArg
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (coefficientCoverProjection T h.valid)))
          hBoundary10).trans List.map_nil)
  have hDerivedBoundaryLength : (coefficientCoverProblem T h.valid).boundary.length = 0 := congrArg List.length hBoundaryNil
  have hs : BoundarySeparation.fullBoundaryResolution T h.valid hinv A
      = trivialMarkedData (coefficientCoverProblem T h.valid).structureMap2 (coefficientCoverProblem T h.valid).ideal
          (coefficientCoverProblem T h.valid).mult (coefficientCoverProblem T h.valid).boundary := by
    show CoordinateCoverResolution.iterateBoundaryResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
        (coefficientCoverProblem T h.valid) ((coefficientCoverProblem T h.valid).boundary.length) = _
    rw [hDerivedBoundaryLength]
    exact iterate_boundary_resolution_zero hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T) _
  obtain ⟨hft, hVc, _, hMarkedAdmissible, heq, _⟩ :=
    BoundarySeparation.auxiliary_problem_properties hCoverCenter hinv P hmono A B hspec T h
  exact coefficient_pullback_one_aux hCoverCenter hSmoothEtale hinv P hmono A B hspec T h hBoundary10 hMult
    e hadm hV (BoundarySeparation.fullBoundaryResolution T h.valid hinv A) hs hft hVc hMarkedAdmissible heq

theorem coefficient_pullback_one_of_coord
    (hCoverCenter : CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T)
    (hBoundary10 : T.boundary = []) (hMult : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hLocalCoords3 : ∀ x : ↥T.scheme, x ∈ (AlgebraicGeometry.Scheme.Hom.ker e).support →
      ∃ (U : T.scheme.Opens) (n : ℕ) (c : EtaleCoordinateChart T.structureMap2 U n) (j : Fin n),
        x ∈ U ∧ restrictIdeal2 (AlgebraicGeometry.Scheme.Hom.ker e) U =
          c.coordinateIdeal ({j} : Finset (Fin n)))
    (hle : AlgebraicGeometry.Scheme.Hom.ker e ≤ T.ideal)
    (hV : (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).Valid3) :
    IsSequencePullback (coefficientCoverProjection T h.valid)
      (resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).toBlowupSequence
      (A 0 (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSequence2 := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine coefficient_pullback_one_of_adapted hCoverCenter hSmoothEtale hinv P hmono A B hspec T h hBoundary10
    hMult e ?_ hV
  intro hLocallyFiniteType4
  have : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hLocallyFiniteType4
  rw [hMult]
  exact adapted_one_of_local_coord_le T.structureMap2 T.ideal
    (AlgebraicGeometry.Scheme.Hom.ker e) hLocalCoords3 hle

theorem coefficient_pullback_one_of_cartier
    (hCoverCenter : CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T)
    (hBoundary10 : T.boundary = []) (hMult : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hIdx8 : IsSmoothEffectiveCartierDivisor T.structureMap2 (AlgebraicGeometry.Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (hIndexJ : T.ideal = pushforwardIdeal e J)
    (hV : (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).Valid3) :
    IsSequencePullback (coefficientCoverProjection T h.valid)
      (resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).toBlowupSequence
      (A 0 (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSequence2 := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine coefficient_pullback_one_of_coord hCoverCenter hSmoothEtale hinv P hmono A B hspec T h hBoundary10 hMult
    e ?_ ?_ hV
  · intro x hx
    exact exists_chart_smooth_cartier_divisor T.structureMap2
      (AlgebraicGeometry.Scheme.Hom.ker e) hIdx8 x hx
  · rw [hIndexJ, pushforwardIdeal_eq_ker]
    intro U
    exact AlgebraicGeometry.Scheme.Hom.le_ker_comp ..

end CoordinateCoverResolutionEquations

end SchemeGeometry
