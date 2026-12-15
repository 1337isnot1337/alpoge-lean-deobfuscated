/- Reading edition
Compares powers of controlled transforms along blowup sequences, proving exceptional
factorizations of controlled ideals when centers lie in the maximal order locus and
deducing power bounds for iterated derivative ideals.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BlowupSequenceData

private theorem controlledIdeal_pow_le_of_factorizations {X : Scheme.{u}} (d : BlowupSequenceData X)
    (K A : X.IdealSheafData) (m l : ℕ) (hbase : K ^ m ≤ A ^ (m - l)) (t : ℕ)
    (ht : t ≤ d.length)
    (hPrev3 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (d.map i) (d.center i) ^ m * B = (d.controlledIdeal A m i).comap (d.map i))
    (hPrevAux : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (d.map i) (d.center i) ^ (m - l) * B =
        (d.controlledIdeal K (m - l) i).comap (d.map i)) :
    d.controlledIdeal K (m - l) t ^ m ≤ d.controlledIdeal A m t ^ (m - l) := by
  revert ht hPrev3 hPrevAux
  induction t with
  | zero =>
      intro _ _ _
      rw [BlowupSequenceData.controlledIdeal_zero, BlowupSequenceData.controlledIdeal_zero,
        ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
      exact Scheme.IdealSheafData.comap_mono (f := d.isoZero.hom) hbase
  | succ n ih =>
      intro ht hPrev3 hPrevAux
      have hn : n < d.length := lt_of_lt_of_le (Nat.lt_succ_self n) ht
      have hBlowupCenter : isEffectiveCartierIdeal (exceptionalIdeal (d.map n) (d.center n)) :=
        exceptionalIdeal_isLocallyPrincipal (d.stepSpec n hn)
      exact controlled_ideal_pow_le_succ d K A m l n hBlowupCenter
        (hPrevAux n (Nat.lt_succ_self n)) (hPrev3 n (Nat.lt_succ_self n))
        (ih (le_of_lt hn) (fun i hi => hPrev3 i (Nat.lt_succ_of_lt hi))
          (fun i hi => hPrevAux i (Nat.lt_succ_of_lt hi)))

theorem controlledIdeal_exceptional_factorization {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (d : BlowupSequenceData X) (p : X ⟶ Spec (CommRingCat.of k)) (A : X.IdealSheafData) (n t : ℕ)
    (ht : t < d.length) [AlgebraicGeometry.IsLocallyNoetherian (d.obj (t + 1))]
    [AlgebraicGeometry.Smooth (d.proj t ≫ p)]
    (E : List (d.obj t).IdealSheafData)
    (hE : CenterHasNormalCrossings (d.proj t ≫ p) (d.center t) E)
    (hSplit23 : ↑(d.center t).support ⊆ orderLocus (d.controlledIdeal A n t) n) :
    ∃ B : (d.obj (t + 1)).IdealSheafData,
      exceptionalIdeal (d.map t) (d.center t) ^ n * B = (d.controlledIdeal A n t).comap (d.map t) := by
  have hle : d.controlledIdeal A n t ≤ d.center t ^ n :=
    le_center_pow_of_order_locus (d.proj t ≫ p) (d.center t) (d.controlledIdeal A n t) E hE n hSplit23
  obtain ⟨B, hB, -⟩ :=
    blowup_exists_unique_pow_quotient (d.map t) (d.center t) (d.controlledIdeal A n t) n
      (d.stepSpec t ht) hle
  exact ⟨B, hB⟩

end BlowupSequenceData

namespace BoundaryStepCompatibility

theorem controlledIteratedDeriv_pow_le
    (hres : BlowupRestrictionProperty.{u}) (hno : BlowupPreservesNoetherian.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult)
    (l : ℕ) (hl : l < T.mult) (t : ℕ) (ht : t ≤ s.length)
    (hPrev3 : ∀ i < t, ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult i).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i))
    (hCenters : ∀ i < t, ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)) :
    controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t ^ (T.mult - l) := by
  have ht' : t ≤ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).length := by
    rw [lift_boundary_resolution_length hres hno T j hj I₀ E₀ s hpr]
    exact ht
  exact BlowupSequenceData.controlledIdeal_pow_le_of_factorizations (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr)
    (iteratedDerivIdealSheaf T.base T.structureMap2 l I₀) I₀ T.mult l
    (IteratedIdealPowerBound.iterated_deriv_ideal_sheaf_pow_le T.base T.structureMap2 hPowerBound22 hl) t ht' hPrev3 hCenters

end BoundaryStepCompatibility

end SchemeGeometry

end
