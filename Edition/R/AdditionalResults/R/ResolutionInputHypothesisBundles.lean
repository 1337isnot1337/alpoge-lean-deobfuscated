/- Reading edition
Packages smoothness, normal crossings and strict transform component hypotheses into input
structures, derives the monomial and boundary case hypothesis bundles, and states tower
compatibility for refined algorithms under bounded hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.RefinedAlgorithmTowerCompatibility
import R.AdditionalResults.R.ResolutionHypothesisPackages
import R.AdditionalResults.B.BlowupHypothesisResultsAssembly
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.C.CoordinateIdealsAndBoundarySmoothness
import R.AdditionalResults.B.BoundaryIntersectionDimensionBound
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.I.IdealOrderOffExceptionalDivisor
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace MonomialCase

structure Inputs : Prop where
  smooth_component_union_center :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J,
          ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((componentUnionIdeal T.boundary J 𝒞 hOpen36).subschemeι ≫ T.structureMap2)
  component_union_has_normal_crossings :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J,
          ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            CenterHasNormalCrossings T.structureMap2 (componentUnionIdeal T.boundary J 𝒞 hOpen36) T.boundary
  geometrySpec :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
          CenterHasNormalCrossings T.structureMap2 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
              ∀ D ∈ T.boundary,
                ∀ x' : ↥X',
                  ∃ (U' : X'.Opens) (ε : ℕ),
                    x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                        (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)
                          ⊆ (D.support : Set ↥T.scheme)) ∧
                      (D.comap π).comap U'.ι =
                        (strictTransformIdeal π Z D).comap U'.ι *
                          (exceptionalIdeal π Z).comap U'.ι ^ ε
  component_subset_boundary_iff_mem :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ boundaryIntersectionComponents T.boundary J,
          ∀ i : Fin T.boundary.length,
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
  resolutionSpec :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J₀,
          ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            isBlowup π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ boundaryIntersectionComponents
                    (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)
                    (Finset.image
                      (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary) J),
                  ∀ genericPoint5 : ↥X', IsGenericPoint genericPoint5 C' →
                    genericPoint5 ∉ (exceptionalIdeal π
                        (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support ∧
                      ∃ C ∈ boundaryIntersectionComponents T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((exceptionalIdeal π
                                (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π genericPoint5 = ξ

theorem monomial_hypotheses_of_inputs (h : Inputs.{u}) : BoundaryIntersectionResults.{u} where
  resolutionData := BoundaryIntersectionDimension.card_lt_dim_of_intersection_nonempty
  smooth_component_union_center := h.smooth_component_union_center
  component_union_has_normal_crossings := h.component_union_has_normal_crossings
  geometrySpec := h.geometrySpec
  component_subset_boundary_iff_mem := h.component_subset_boundary_iff_mem
  resolutionSpec := h.resolutionSpec
  boundary_intersection_smooth := StandardBoundaryProperties.boundary_intersection_smooth
  blowupChartAt := fun T hT X' π Z hπ x' hx' A =>
    orderAt_comap_off_exceptional T hT Z X' π hπ x' hx' A
  boundary_order_eq_one := StandardBoundaryProperties.boundary_order_eq_one

end MonomialCase

namespace BoundaryCase

structure Inputs : Prop extends MonomialCase.Inputs.{u} where
  boundary4 :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
          CenterHasNormalCrossings T.structureMap2 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  IsIrreducibleComponentOf C' ((strictTransformIdeal π Z D).support : Set ↥X') →
                    ∃ (genericPoint5 : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({genericPoint5} : Set ↥X') ∧
                        genericPoint5 ∉ (exceptionalIdeal π Z).support ∧
                          IsIrreducibleComponentOf C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π genericPoint5} : Set ↥T.scheme)

theorem boundary_hypotheses_of_inputs (h : Inputs.{u}) : BlowupBoundaryMonomialHypotheses.{u} where
  boundary4 := h.boundary4
  monomial := MonomialCase.monomial_hypotheses_of_inputs h.toInputs

theorem refine_algorithm_tower_compatible (h : Inputs.{u})
    (hres : BlowupRestrictionProperty.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u})
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) :
    TowerCompatibility (fun d => d ≤ n) ((resolutionComponents hres).refineAlgorithm A) A :=
  refine_algorithm_tower_compat
    (boundary_hypotheses_of_inputs h) hres n A B hspec

end BoundaryCase

end SchemeGeometry
