/- Reading edition
Uses clopen irreducible components and the differential power condition to establish
support avoidance and, with bounded order, standardness of the induced boundary problem.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SimpleNormalCrossingsOnBoundaryComponents
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.O.OrderGapFromIteratedIdealPowerBounds
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryRestrictionDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.SmoothSchemeComponentsDisjoint
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem isClopen_component_of_disjoint {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) : IsClopen K := by
  have hKc : IsClosed K := isClosed_of_mem_irreducibleComponents K hK
  have hcompl : Kᶜ = ⋃₀ (irreducibleComponents S \ {K}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩, ?_⟩
      · simp only [Set.mem_singleton_iff]
        intro h
        exact hx (by rw [← h]; exact (irreducibleComponent_property x).2.1 rfl)
      · exact (irreducibleComponent_property x).2.1 rfl
    · rintro ⟨C, ⟨hC, hCK⟩, hxC⟩ hxK
      have hCNeK : C ≠ K := by
        intro h
        exact hCK (by simp [h])
      exact Set.disjoint_left.mp (hsep C hC K hK hCNeK) hxC hxK
  have hFiniteComponents : (irreducibleComponents S).Finite := NoetherianSpace.finite_irreducibleComponents
  have hfin : (irreducibleComponents S \ {K}).Finite :=
    Set.Finite.subset hFiniteComponents Set.sdiff_subset
  refine ⟨hKc, ?_⟩
  rw [← isClosed_compl_iff, hcompl, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)

theorem connectedComponent_subset_of_disjoint {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) {x : S} (hx : x ∈ K) :
    connectedComponent x ⊆ K :=
  (isClopen_component_of_disjoint hsep hK).connectedComponent_subset hx

namespace BoundaryStepCompatibility

private theorem smooth_boundary_subscheme (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := List.getElem_mem hj
  have hDiv : IsSmoothEffectiveCartierDivisor T.structureMap2 (T.boundary.get ⟨j, hj⟩) :=
    ((simple_normal_crossings_iff T.structureMap2 T.boundary).mp hV.hChart8).1 _ hmem
  exact ((smooth_effective_cartier_divisor_iff _ _).mp hDiv).2

private theorem noetherian_space_boundary_subscheme (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (j : ℕ) (hj : j < T.boundary.length) :
    NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.is_noetherian
  have : NoetherianSpace ↥T.scheme := inferInstance
  exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι).isInducing.noetherianSpace

private theorem ker_open_comp_ne_top_of_mem {X Z : Scheme.{u}} (hX : NoetherianSpace ↥X) (V : X.Opens)
    (g : X ⟶ Z) (x : ↥X) (hx : x ∈ V) :
    AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g) ≠ ⊤ := by
  have := hX
  have : NoetherianSpace ↥V.toScheme := inferInstanceAs (NoetherianSpace ↥(V : Set ↥X))
  intro h
  have : AlgebraicGeometry.QuasiCompact (V.ι ≫ g) := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hx' : x ∈ Set.range ⇑V.ι := by simpa using hx
  obtain ⟨y, hy⟩ := hx'
  have h3 : ⇑g x ∈ ((AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g)).support : Set ↥Z) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
    exact subset_closure ⟨y, by simp [hy]⟩
  rw [h] at h3
  simp at h3

theorem support_avoids_components_of_top (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (j : ℕ) (hj : j < T.boundary.length)
    (hDataZ : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤) :
    SupportContainsNoComponent
      ((BoundaryStepCompatibility.identityPullbackIdeal T).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have hSmooth31 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) :=
    smooth_boundary_subscheme T hV j hj
  have hNoetherianSub : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherian_space_boundary_subscheme T hV j hj
  have := hNoetherianSub
  have hIdealProp : IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult := hDiffPower2
  have hcs : orderLocus T.ideal T.mult = (T.ideal.support : Set ↥T.scheme) :=
    order_locus_eq_support T.base T.structureMap2 T.ideal T.mult hIdealProp hV.one_le_mult
  have hdisj : ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      C₁ ≠ C₂ → Disjoint C₁ C₂ :=
    smooth_components_disjoint T.base (T.boundary.get ⟨j, hj⟩).subscheme
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) hSmooth31
  have hopen := is_open_boundary_components_standard T hV j hj
  rw [BoundaryStepCompatibility.boundaryComponentIdeal_of_open T j hj hopen] at hDataZ
  have hI : BoundaryStepCompatibility.identityPullbackIdeal T = T.ideal := by
    show T.ideal.comap (𝟙 T.scheme) = T.ideal
    simp
  rw [hI, support_contains_no_component_iff]
  intro C hC hsub
  have hirr : IsIrreducible C := hC.1
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have hCSubsetOrderLocus : C ⊆ ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult := by
    intro y hy
    have h1 : y ∈ ((T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι).support :
        Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := hsub hy
    rw [Set.mem_preimage, hcs]
    simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using h1
  have hxV : connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult :=
    fun z hz => hCSubsetOrderLocus (connectedComponent_subset_of_disjoint hdisj hC hxC hz)
  exact absurd hDataZ (ker_open_comp_ne_top_of_mem hNoetherianSub _ _ x hxV)

theorem standard_boundaryProblemOfTop (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hStageProp : T.OrderBoundedByMult) (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (j : ℕ)
    (hj : j < T.boundary.length) (hDataZ : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤) :
    (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have := hV.valid6
  have hSmooth31 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) :=
    smooth_boundary_subscheme T hV j hj
  have := hSmooth31
  have hLocFinType : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) := inferInstance
  have hBoundarySnc : IsSimpleNormalCrossings ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2)
      ((T.boundary.eraseIdx j).map fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) :=
    snc_on_boundary_component T.structureMap2 T.boundary hV.hChart8 j hj
  have hIdPullbackBoundary : BoundaryStepCompatibility.identityPullbackBoundary T = T.boundary := by
    show List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary = T.boundary
    simp
  have hBoundarySnc2 : IsSimpleNormalCrossings ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2)
      (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((BoundaryStepCompatibility.identityPullbackBoundary T).eraseIdx j))) := by
    rw [hIdPullbackBoundary, List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))]
    exact hBoundarySnc
  exact ⟨hV.charZero, hLocFinType,
    support_avoids_components_of_top T hV hDiffPower2 j hj hDataZ, hV.one_le_mult, hqc, hSmooth31, hBoundarySnc2⟩

end BoundaryStepCompatibility

end SchemeGeometry

end
