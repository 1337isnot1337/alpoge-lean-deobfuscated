/- Reading edition
Defines explicit numerical bounds and formulates how weighted tangent height estimates
imply uniform bounds for equivariant polarizations, projective presentations,
certificates, and good reduction classes.
-/

import P.Periods.T.ThetaCertificateSearchCriteria
import P.Periods.C.ConstantBoundConsequences
import P.Periods.E.EffectivePeriodPolynomialEnumeration

namespace PeriodLatticeRealization.Witnesses

open AbelianVarietyGalois NumberField FieldOfDefinitionBounds Independence4 WeilHeight Height

def boundedListsTotalLength (H : ℕ) : ℕ := ((boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def searchBound (b n E : ℕ) : ℕ :=
  let Y := selfPowerBound E * (torsionLevelBound b n * (torsionLevelBound b n).factorial + torsionLevelBound b n + 1)
  traceGenerationBound ((boundedListsTotalLength (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def sumOfFactorialBounds (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (finalCoordinateBound (t * t)).factorial * (finalCoordinateBound (t * t)).factorial

def factorialBound3 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * approximationBound (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

def combinedFactorialProductBound (t : ℕ) : ℕ := (combinedBoundWithExtraFactor (factorialBound3 t)).factorial * t.factorial * t.factorial

def levelSixteenFactorialBound (t : ℕ) : ℕ := combinedFactorialProductBound (t + (16 ^ t) ^ t * 16)

def dimensionAdjustedFactorialBound (b S : ℕ) : ℕ := levelSixteenFactorialBound (sumOfFactorialBounds (S + 16 * b) + 2 * b)

def powerTowerBound (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def adjustedCurvePointCountBound (t : ℕ) : ℕ := powerTowerBound (squaredProductBound t) + t * t

def heightBound15 (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def thetaLocusComplexityBound (n : ℕ) : ℕ := 3 ^ (heightBound15 (n + 8) + n)

def compositeThetaBound (b S k : ℕ) : ℕ :=
  thetaLocusComplexityBound (degreeDiscriminantBound (b + 8 + k.factorial) + S + (9 * b + (adjustedCurvePointCountBound (S + 16 * b + k)).factorial))

def enumerationBound2 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (selfPowerBound D * (n * n.factorial + n + 1)) + (torsionFieldDegreeBound (b + t) +
    3 ^ (selfPowerBound (torsionFieldDegreeBound (b + t)) * (n * n.factorial + n + 1))) + (compositeThetaBound b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + heightBound15 B

def projectivePresentationBound (b n S : ℕ) : ℕ := degreeHeightBound2 b n (dimensionAdjustedFactorialBound b S).factorial
  (enumerationBound2 b n S (presentationTorsionLevel b (dimensionAdjustedFactorialBound b S).factorial))

def presentationCoefficientBound (b n S : ℕ) : ℕ :=
  let k := (dimensionAdjustedFactorialBound b S).factorial
  let B := enumerationBound2 b n S (presentationTorsionLevel b k)
  let D := degreeHeightBound2 b n k B + n * B * (2 * presentationTorsionLevel b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def thetaPigeonholeSumBound (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := degreeDiscriminantBound (b + 8 * twiceFactorialPeriodBound g + k.factorial) + compositeThetaBound b S k + (g + g + 1 + 8 * twiceFactorialPeriodBound g)
  thetaHeightPigeonholeBound g (8 * twiceFactorialPeriodBound g) (3 ^ (heightBound15 Y + Y)) * 2 ^ k.factorial ^ (g + g)

def supportPowerCountBound (n : ℕ) : ℕ := boundedListsTotalLength (factorialExponentialBound n) * n ^ boundedListsTotalLength (factorialExponentialBound n)

def combinedEncodingCountBound (b n S : ℕ) : ℕ :=
  thetaPigeonholeSumBound b S (dimensionAdjustedFactorialBound b S) * supportPowerCountBound (3 ^ (2 * b * (2 * b)) + n + 3)

structure Bounded2 (b n S : ℕ) : Prop where
  exists_polarization2 : HoldsForBoundedFields b n fun F => ∀ χ, IsCyclotomicCharacter χ →
    ∃ P, IsPolarizationForm F.complex P (dimensionAdjustedFactorialBound b S).factorial ∧ ∀ s, ScalesPolarization (F.law s) (χ s) P P
  equations : ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K), Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    HasGoodReductionAbove b n A → HasBoundedProjectivePresentation (projectivePresentationBound b n S) (logHeight₁ · ≤ projectivePresentationBound b n S) A
  certificateOfLists : ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K), 2 ≤ n → Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → HasGoodReductionAbove b n A →
      ∃ m, ∃ c : ThetaCertificate (dim A) (dimensionAdjustedFactorialBound b S).factorial m,
        c.IsValidCertificate2 K n ∧ c.Small2 (presentationCoefficientBound b n S) ∧ c.PresentsVariety A
  classes : ∀ g ≤ b, GoodReductionFinitenessBound g (min b n) n (combinedEncodingCountBound b n S)

def UniformBoundsOfWeightedTangent : Prop :=
  ∀ e C, HeightFunctions.EliminationBound e C → ∀ b n E, uniformLevelHeightBound e C b ≤ E → Bounded2 b n (searchBound b n E)

end PeriodLatticeRealization.Witnesses
