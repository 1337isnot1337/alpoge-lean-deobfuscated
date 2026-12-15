/- Reading edition
For a closed immersion whose kernel contains no component, pushed-forward ideals have
order at most one in smooth ambient space, and the subscheme has strictly smaller
dimension.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.J.JacobianCoordinateIdealOrder
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.K.KrullDimensionDropForClosedSubsets
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private theorem smooth_ker_subscheme_comp {k : Type u} [Field k] {X X' : Scheme.{u}}
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.Smooth (τ ≫ p)] :
    AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := by
  have key : inv τ.toImage ≫ τ = τ.ker.subschemeι :=
    (IsIso.inv_comp_eq _).mpr τ.toImage_imageι.symm
  have h2 : τ.ker.subschemeι ≫ p = inv τ.toImage ≫ (τ ≫ p) := by
    rw [← Category.assoc, key]
  rw [h2]
  infer_instance

theorem ker_le_map {X X' : Scheme.{u}} (f : X ⟶ X') (I : X.IdealSheafData) :
    f.ker ≤ I.map f := by
  have h : (⊥ : X.IdealSheafData).map f ≤ I.map f :=
    Scheme.IdealSheafData.map_mono f bot_le
  rwa [Scheme.IdealSheafData.map_bot] at h

theorem order_map_le_one_of_smooth_closed {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ]
    [AlgebraicGeometry.Smooth (τ ≫ p)]
    (hKerEq14 : SupportContainsNoComponent τ.ker) (I : X.IdealSheafData) (x : ↥X') :
    orderAt (I.map τ) x ≤ 1 := by
  refine le_trans (order_at_antitone (ker_le_map τ I) x) ?_
  by_cases hx : x ∈ τ.ker.support
  · have : AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := smooth_ker_subscheme_comp p τ
    obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
      exists_chart_for_smooth_center p τ.ker x hx
    have hD' : τ.ker.comap U.ι = c.coordinateIdeal S := hD
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · subst hS
      exfalso
      have hEmptyEq : c.coordinateIdeal (∅ : Finset (Fin m))
          = (⊥ : (affineCoordinateSpace k m).IdealSheafData).comap c.map := by
        rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_subspace_ideal_empty]
      have hUSubSupport : (U : Set ↥X') ⊆ (τ.ker.support : Set ↥X') := by
        intro y hy
        have hy' : y ∈ Set.range ⇑U.ι.base := by
          rw [Scheme.Opens.range_ι]
          exact hy
        obtain ⟨z, rfl⟩ := hy'
        have h1 : z ∈ ((τ.ker.comap U.ι).support : Set ↥U.toScheme) := by
          rw [hD', hEmptyEq, support_comap_eq_preimage]
          simp [Scheme.IdealSheafData.support_bot]
        rw [support_comap_eq_preimage] at h1
        exact h1
      have hComponentMem : irreducibleComponent x ∈ irreducibleComponents ↥X' :=
        irreducibleComponent_mem_irreducibleComponents x
      refine hKerEq14 _ hComponentMem ?_
      have hComponentSub := closure_inter_open_eq_of_irreducible (isClosed_irreducibleComponent)
        (isIrreducible_irreducibleComponent) U.2 ⟨x, mem_irreducibleComponent, hxU⟩
      rw [← hComponentSub]
      refine closure_minimal ?_ (τ.ker.support).2
      exact fun y hy => hUSubSupport hy.2
    · exact coordinate_ideal_order_le_one p hU c S j hj τ.ker hD x hxU
  · have h0 : orderAt τ.ker x = 0 := (order_at_eq_zero_iff τ.ker x).mpr hx
    rw [h0]
    exact zero_le

theorem dim_lt_of_closed_immersion_no_component {k : Type u} [Field k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] [Nonempty ↥X]
    (hKerEq14 : SupportContainsNoComponent τ.ker) :
    schemeDimNat X < schemeDimNat X' := by
  have hfin : topologicalKrullDim ↥X' < ⊤ :=
    scheme_dim_lt_top_of_finiteType p ‹AlgebraicGeometry.LocallyOfFiniteType p›
      ‹AlgebraicGeometry.QuasiCompact p›
  have hClosedEmb : Topology.IsClosedEmbedding ⇑τ.base :=
    AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ
  obtain ⟨z⟩ := ‹Nonempty ↥X›
  refine scheme_dim_lt_of_closed_no_component X' X (Set.range ⇑τ.base) hClosedEmb.isClosed_range
    ⟨τ.base z, z, rfl⟩ ?_ hfin hClosedEmb.toIsEmbedding.toHomeomorph
  intro C hC hsub
  exact hKerEq14 C hC (hsub.trans τ.range_subset_ker_support)

end SchemeGeometry
