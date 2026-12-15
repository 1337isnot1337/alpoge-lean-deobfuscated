/- Reading edition
Proves that order does not exceed the center order along the exceptional divisor after
blowup, packages boundary and monomial hypotheses, and assembles them into blowup results
and tower compatibility of refinement.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.B.BlowupRestrictionToClosedSubschemes
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.E.ExceptionalPowerQuotientOrderBound
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionHypothesisPackages
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem transform_order_le_on_exceptional :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
          CenterHasNormalCrossings T.structureMap2 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, orderAt J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    exceptionalIdeal π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (exceptionalIdeal π Z).support, orderAt J' x' ≤ (c : ℕ∞) := by
  intro T hT Z hZProp hZAux X' π hπ J c hcProp J' hJ' x' hx'
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hT.smooth
  have hN : AlgebraicGeometry.IsNoetherian T.scheme := hT.is_noetherian
  have hLocNoetherian : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have hXLocNoetherian : AlgebraicGeometry.IsLocallyNoetherian X' :=
    locally_noetherian_of_blowup π Z hπ
  have hsub : (Z.support : Set ↥T.scheme) ⊆ orderLocus J c := by
    intro x hx
    exact (mem_order_locus_iff J c x).2 (hcProp x hx).ge
  have hI : J ≤ Z ^ c :=
    le_center_pow_of_order_locus T.structureMap2 Z J T.boundary hZAux c hsub
  have hJEq : J' = exceptionalPowerQuotient π Z J c hπ hI :=
    eq_exceptional_power_quotient π Z J c hπ hI J' hJ'
  rw [hJEq]
  refine quotient_order_le_of_image T.base T.structureMap2 π Z T.boundary
    hZAux hπ J c hI x' ?_
  have h1 : π x' ∈ (Z.support : Set ↥T.scheme) :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.1
      (by rw [← exceptional_ideal_eq_comap π Z]; exact hx')
  exact le_of_eq (hcProp _ h1)

structure BlowupBoundaryMonomialHypotheses : Prop where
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
  monomial : BoundaryIntersectionResults.{u}

theorem BlowupHypothesisResults.of_boundary_monomial (h : BlowupBoundaryMonomialHypotheses.{u}) :
    BlowupHypothesisResults.{u} where
  resolution2 := transform_order_le_on_exceptional
  boundary4 := h.boundary4
  monomial := h.monomial

theorem refine_algorithm_tower_compat
    (h : BlowupBoundaryMonomialHypotheses.{u}) (hres : BlowupRestrictionProperty.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u})
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) :
    TowerCompatibility (fun d => d ≤ n) ((resolutionComponents hres).refineAlgorithm A) A :=
  refineAlgorithm_tower_compatible_of_results
    (BlowupHypothesisResults.of_boundary_monomial h) hres n A B hspec

end SchemeGeometry

end
