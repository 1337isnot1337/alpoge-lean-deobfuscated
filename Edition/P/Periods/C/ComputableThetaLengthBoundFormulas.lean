/- Reading edition
Combines degree, height and sampling estimates into explicit numerical bounds and
formulates their validity and computability under matrix height hypotheses.
-/

import P.Periods.V.VanishingAlongMultiplesFromInitial
import P.Periods.T.ThetaSamplingAndHeightBounds
import P.Periods.D.DenseCyclicThetaOrbitBounds
import P.Periods.I.IteratedTorsionBoundSpecification
import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers

namespace PeriodLatticeRealization

open Bound3 HeightFunctions

def fieldDegreeHeightOverhead (d : ℕ) : ℕ := (d + 1 + ((d ^ 2 + 1 + 2 + 2) * d + (d + 1) + (d ^ 2 + 1 + 2) * d)) * d * d

def boundedListsTotalLength (B : ℕ) : ℕ := ((boundedIntLists ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum

def thetaSamplingHeightFactor (g N d : ℕ) : ℕ := d * (thetaHeightMultiplier g N + fieldDegreeHeightOverhead d) + 1

def thetaExtensionDegreeBound (g N d : ℕ) : ℕ := ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16

def thetaSupportAdjustedBound (g N d c : ℕ) : ℕ :=
  c + (1 + c) * thetaSectionDimBound g N (1 + boundedListsTotalLength (3 ^ (1 + c * 2 + 4 ^ g * d + d))) ^ 2

variable (e C : ℕ → ℕ → ℕ) (g N d : ℕ)

def thetaSamplingSumBound : ℕ := thetaSamplingHeightFactor g N d * (thetaSectionDimBound g N ((List.range (d + 1)).map fun k =>
    thetaSamplingDegree (e k) g N (thetaSamplingHeightFactor g N d)).sum ^ 2 + (d * thetaLogHeightComparisonBound g N + 4 ^ g + 1) * d + 1) +
  d * ((List.range (d + 1)).map fun k =>
    ((List.range (bound (e k) (thetaHeightBoundInput g N (thetaSamplingHeightFactor g N d)) + 1)).map (C k)).sum).sum

def thetaLowerLengthBound : ℕ := thetaSupportAdjustedBound g N d (thetaSamplingSumBound e C g N d)

def thetaExtensionAdjustedBound : ℕ := thetaLowerLengthBound e C g N (thetaExtensionDegreeBound g N d) + thetaExtensionDegreeBound g N d

def ComputableThetaLengthBounds : Prop := ∀ e C : ℕ → ℕ → ℕ,
  (∀ g N d : ℕ, g ≠ 0 → 2 * reductionConstant g ≤ N →
    (4 ∣ N → (∀ k ≤ d, MatrixHeightBound k (e k) (C k)) → LogHeightBoundedByThetaHeight g N d (thetaLowerLengthBound e C g N d) fun _ => True) ∧
      (8 ∣ N → (∀ k ≤ thetaExtensionDegreeBound g N d, MatrixHeightBound k (e k) (C k)) →
        DenseThetaOrbitBound g N d (thetaExtensionAdjustedBound e C g N d))) ∧
  (Computable₂ e → Computable₂ C → (Computable fun x : ℕ × ℕ × ℕ => thetaLowerLengthBound e C x.1 x.2.1 x.2.2) ∧
    Computable fun x : ℕ × ℕ × ℕ => thetaExtensionAdjustedBound e C x.1 x.2.1 x.2.2)

end PeriodLatticeRealization
