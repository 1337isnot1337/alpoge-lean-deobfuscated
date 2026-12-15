/- Reading edition
Formulates étale comparison of adapted hypersurfaces and packages hypotheses governing
transforms of the penultimate ideal, resolution centers, and agreement of blowup lifts.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def EtaleAdaptedHypersurfaceComparison : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    PenultimateProductContainment k p A μ →
    (∀ x : ↥P, orderAt A x ≤ (μ : ℕ∞)) →
    ∀ (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData),
      IsSimpleNormalCrossings p (H₁ :: N) → IsSimpleNormalCrossings p (H₂ :: N) →
      IsAdaptedHypersurface k p A μ H₁ → IsAdaptedHypersurface k p A μ H₂ →
      ∃ (V : Scheme.{u}) (ψ₁ ψ₂ : V ⟶ P) (_ : AlgebraicGeometry.Etale ψ₁)
        (_ : AlgebraicGeometry.Etale ψ₂)
        (_ : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ p))
        (hft : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ p)),
        ψ₁ ≫ p = ψ₂ ≫ p ∧
        orderLocus A μ ⊆ Set.range ψ₁.base ∧
        orderLocus A μ ⊆ Set.range ψ₂.base ∧
        A.comap ψ₁ = A.comap ψ₂ ∧
        H₁.comap ψ₁ = H₂.comap ψ₂ ∧
        N.map (fun D => D.comap ψ₁) = N.map (fun D => D.comap ψ₂) ∧
        (@penultimateIdeal k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₁ =
          (@penultimateIdeal k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₂

def PenultimateIdealTransformExistence : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (V : Scheme.{u})
      (q : V ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
      [AlgebraicGeometry.LocallyOfFiniteType q]
      (A' : V.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ (E' : List V.IdealSheafData) (u : MarkedBlowupSequence q A' μ E'),
      (∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj2 i)) →
      (∀ i : ℕ, i < u.length → ∀ J : (u.obj2 i).IdealSheafData,
        (((u.center i).support : Set ↥(u.obj2 i)) ⊆ ((J.support : Set ↥(u.obj2 i)))) →
        J ≤ u.center i) →
      ∃ c : ∀ i : ℕ, (u.obj2 i).IdealSheafData,
        c 0 = (penultimateIdeal k q A' μ).comap u.isoZero.hom ∧
        (∀ i : ℕ, i < u.length →
          exceptionalIdeal (u.stepMap2 i) (u.center i) * c (i + 1) =
            (c i).comap (u.stepMap2 i)) ∧
        (∀ i : ℕ, i < u.length → c i ≤ u.center i)

namespace AdaptedHypersurfaceComparison

structure HypersurfaceComparisonHypotheses : Prop where
  idealPullback : PenultimateIdealTransformExistence.{u}
  center_support_maps_to_orderLocus : ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (s : T.Resolution3) (i : ℕ),
    i < s.length → ∀ x : ↥(s.obj2 i),
      x ∈ (((s.center i).support : Set ↥(s.obj2 i))) →
      (s.structureMap2 i).base x ∈ orderLocus T.ideal T.mult
  iterated_power_bound_comap_smooth : ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
        [AlgebraicGeometry.LocallyOfFiniteType q],
      IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult →
      IteratedIdealPowerBound T.base q (T.ideal.comap h) T.mult
  schemeDimNat_le_of_etale : ∀ (V P : Scheme.{u}) (f : V ⟶ P) [AlgebraicGeometry.Etale f]
      [AlgebraicGeometry.IsLocallyNoetherian P],
      topologicalKrullDim ↥P < ⊤ → schemeDimNat V ≤ schemeDimNat P
  marked_stages_locally_noetherian : ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (s : T.Resolution3) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.obj2 i)
  blowup_lift_agreement_holds : BlowupLiftAgreement.{u}
  centerCompat2 : ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ∀ J : X.IdealSheafData,
        (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z
  orderCompat : EtaleAdaptedHypersurfaceComparison.{u}
  is_sequence_pullback : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : BlowupSequence2 X')
      (s : BlowupSequence2 X), isPullbackAfterOmittingEmptyCenters φ s' s →
      (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.obj2 i))).Nonempty) →
      (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.obj2 i))),
        (s.structureMap2 i).base x ∈ Set.range φ.base) →
      IsSequencePullback φ s' s
  pullbackCompat : ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structureMap2 = q → (T.pullbackAlong Y q h).Valid3

end AdaptedHypersurfaceComparison

end SchemeGeometry

end
