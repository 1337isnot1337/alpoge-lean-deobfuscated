/- Reading edition
Defines a single explicit growth function (a+g+2)^(6a+50) and states that it dominates all
intermediate count and size bounds needed in the assembly.
-/

import P.ExplicitBounds.E.EvaluationTupleBoundStatements

section

namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ProjectiveEstimates.OrderedLevels ProjectiveEstimates.LevelBounds

def masterBound (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def TransferComplexityGrowth : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + pointCountBound N s' W ≤ masterBound a g ∧ pointSizeBound N g W D l' ≤ masterBound a g ∧
    2 * (combinedDegreeBound3 N g W D l' + 1) * (pointCountBound N s' W * pointSizeBound N g W D l' + 1) ≤ masterBound a g ∧
    countingBound2 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ masterBound a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        masterBound a g ∧
    masterBound a g ≤ baseGrowth a g

def RegularBoxTransfer : Prop := LiftedSystemRegular → EvaluationTupleBounds → NonsingularRowSelection → BoundedAgreementCount →
  SpecializedSizeParams → TransferComplexityGrowth → encodingReduction

end ArithBounds.ProjectiveEstimates.TransferCertificate
