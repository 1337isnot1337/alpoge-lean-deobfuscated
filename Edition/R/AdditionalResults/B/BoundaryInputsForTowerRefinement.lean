/- Reading edition
Combines hypotheses on transformed boundary components and blowups with existing geometric
results to derive tower compatibility for the refined resolution algorithm.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.B.BoundaryPullbackLocalFactorization
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionInputHypothesisBundles
import R.AdditionalResults.R.ResolutionHypothesisPackages
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryComponentUnionCenters
import R.AdditionalResults.B.BoundaryIntersectionComponentIncidence
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryRefinement

structure Inputs : Prop where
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

theorem to_tower_refinement_inputs (h : Inputs.{u}) :
    BoundaryCase.Inputs.{u} where
  smooth_component_union_center := BoundaryComponentUnionCenters.smooth_component_union_center
  component_union_has_normal_crossings := BoundaryComponentUnionCenters.component_union_has_normal_crossings
  geometrySpec := _root_.SchemeGeometry.boundary_pullback_local_factorization
  component_subset_boundary_iff_mem := _root_.SchemeGeometry.component_subset_boundary_iff_mem
  resolutionSpec := h.resolutionSpec
  boundary4 := h.boundary4

theorem refine_algorithm_tower_compatible (h : Inputs.{u})
    (hres : BlowupRestrictionProperty.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u})
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) :
    TowerCompatibility (fun d => d ≤ n) ((resolutionComponents hres).refineAlgorithm A) A :=
  BoundaryCase.refine_algorithm_tower_compatible
    (to_tower_refinement_inputs h) hres n A B hspec

end BoundaryRefinement

end SchemeGeometry

end
