/- Reading edition
Packages assumptions for standard resolution problems, including a condition excluding
exceptional components from the support of the residual ideal after removing a prescribed
exceptional power.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionTransportByIsomorphisms
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure ResolutionBlowupHypotheses : Prop where
  auxiliary_divisor_iso_transport : AuxiliaryDivisorIsoTransport.{u}
  blowupComponent : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
      CenterHasNormalCrossings T.structureMap2 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → orderAt J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      exceptionalIdeal π Z ^ c * J' = J.comap π →
    ∀ C' : Set ↥X', IsIrreducibleComponentOf C' (↑(exceptionalIdeal π Z).support : Set ↥X') →
      ¬ C' ⊆ (↑J'.support : Set ↥X')
  baseChangeIdealAt : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (I : T.scheme.IdealSheafData) (y : ↥(T.baseChange2 L f).scheme),
      orderAt (I.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))) y =
        orderAt I ((pullback.fst T.structureMap2 (fieldSpecMap T.base L f)).base y)
  resolution2 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
      CenterHasNormalCrossings T.structureMap2 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → orderAt J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      exceptionalIdeal π Z ^ c * J' = J.comap π →
    ∀ x' : ↥X', x' ∈ (exceptionalIdeal π Z).support → orderAt J' x' ≤ (c : ℕ∞)
  baseChangeFactorization : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
      (T.baseChange2 L f).Valid3 →
    ∀ M N : T.scheme.IdealSheafData,
      BoundaryFactorization T.boundary T.ideal M N →
      BoundaryFactorization (T.baseChange2 L f).boundary (T.baseChange2 L f).ideal
        (M.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))
        (N.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))
  pullbackFactorization : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      (T.pullbackAlong Y q h).Valid3 →
    ∀ M N : T.scheme.IdealSheafData,
      BoundaryFactorization T.boundary T.ideal M N →
      BoundaryFactorization (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal
        (M.comap h) (N.comap h)
  factorizationExists : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∃ M N : T.scheme.IdealSheafData, BoundaryFactorization T.boundary T.ideal M N
  factorizationUnique : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ M N M' N' : T.scheme.IdealSheafData,
      BoundaryFactorization T.boundary T.ideal M N →
      BoundaryFactorization T.boundary T.ideal M' N' →
      M = M' ∧ N = N'
  boundary4 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
      CenterHasNormalCrossings T.structureMap2 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
    ∀ D ∈ T.boundary,
    ∀ C' : Set ↥X', IsIrreducibleComponentOf C' (↑(strictTransformIdeal π Z D).support : Set ↥X') →
      ∃ (η' : ↥X') (C : Set ↥T.scheme),
        C' = closure {η'} ∧
        η' ∉ (exceptionalIdeal π Z).support ∧
        IsIrreducibleComponentOf C (↑D.support : Set ↥T.scheme) ∧
        ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
        C = closure {π.base η'}
  monomialData : BoundaryIntersectionHypotheses.{u}

end SchemeGeometry

end
