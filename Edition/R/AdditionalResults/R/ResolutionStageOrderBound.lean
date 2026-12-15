/- Reading edition
Proves that an initial order bound by the multiplicity persists at every stage of a
resolution of a standard problem.
-/

import Mathlib
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.E.ExceptionalPowerQuotientOrderBound
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem orderAt_le_mult_at_resolution_stage (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) (s : T.Resolution3) :
    ∀ (i : ℕ), i ≤ s.toBlowupSequence2.length →
      ∀ x : ↥(s.toBlowupSequence2.obj2 i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞) := by
  have : CharZero T.base := hT.charZero
  intro i
  induction i with
  | zero =>
      intro _ x
      have : AlgebraicGeometry.IsOpenImmersion s.toBlowupSequence2.isoZero.hom := inferInstance
      rw [s.boundary5, order_at_comap_open_immersion]
      exact hSplit23 _
  | succ n ih =>
      intro hn x
      have hn' : n < s.toBlowupSequence2.length := hn
      have ihPrev := ih (le_of_lt hn')
      have hno : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 (n + 1)) :=
        MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hT s (n + 1) hn
      have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSequence2.obj2 (n + 1)) := inferInstance
      have hSmoothStage : AlgebraicGeometry.Smooth (s.stageStructureMap n) :=
        MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hT s n (le_of_lt hn')
      have hStageProp : CenterHasNormalCrossings (s.stageStructureMap n) (s.toBlowupSequence2.center n) (s.boundary n) := by
        rw [MarkedBlowupSequence.stageStructureMap_eq]
        exact s.component_union_has_normal_crossings n hn'
      have hle : s.ideal n ≤ s.toBlowupSequence2.center n ^ T.mult :=
        le_center_pow_of_order_locus (s.stageStructureMap n) (s.toBlowupSequence2.center n) (s.ideal n)
          (s.boundary n) hStageProp T.mult (s.stepValid n hn')
      have heq : s.ideal (n + 1) =
          exceptionalPowerQuotient (s.toBlowupSequence2.stepMap2 n) (s.toBlowupSequence2.center n)
            (s.ideal n) T.mult (s.toBlowupSequence2.step_center_spec n hn') hle :=
        eq_exceptional_power_quotient (s.toBlowupSequence2.stepMap2 n) (s.toBlowupSequence2.center n)
          (s.ideal n) T.mult (s.toBlowupSequence2.step_center_spec n hn') hle
          (s.ideal (n + 1)) (s.idealStep n hn')
      rw [heq]
      exact quotient_order_le_of_global_bound T.base (s.stageStructureMap n)
        (s.toBlowupSequence2.stepMap2 n) (s.toBlowupSequence2.center n) (s.boundary n) hStageProp
        (s.toBlowupSequence2.step_center_spec n hn') (s.ideal n) T.mult hle ihPrev x

end SchemeGeometry
