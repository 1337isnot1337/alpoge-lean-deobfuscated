/- Reading edition
Formulates finite place identities, valuation sum bounds and radical comparisons, then
specifies how these estimates reduce two weighted height inequalities to uniform abc
hypotheses.
-/

module
public import P.Arithmetic.W.WeightedAbcAndEllipticHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain Real Module StatementData Height

def FinitePlacePosLogFormula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(projectiveVanishingOrder v x : ℝ)) * logNorm2 v

def PoleSumHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(projectiveVanishingOrder v x : ℝ)) * logNorm2 v) ≤ logHeight₁ x

def VanishingOrderInverseIdentity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    projectiveVanishingOrder v x⁻¹ = -projectiveVanishingOrder v x

def ZeroSumHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (projectiveVanishingOrder v x : ℝ) * logNorm2 v) ≤ logHeight₁ x

def NatCastLogHeightFormula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n

def SubOneLogHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2

def FiniteVanishingOrderSupport : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v x ≠ 0}.Finite

def WeightedRadicalComparison : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      logarithmicRadical2 x ≤ weightedLogRadical a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (projectiveVanishingOrder v x : ℝ) * logNorm2 v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (projectiveVanishingOrder v (x - 1) : ℝ) * logNorm2 v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(projectiveVanishingOrder v x : ℝ)) * logNorm2 v)) / finrank ℚ F

def WeightedAbcReduction : Prop :=
  PoleSumHeightBound → ZeroSumHeightBound → SubOneLogHeightBound → WeightedRadicalComparison → UniformNumberFieldAbc → UniformWeightedAbc

def WeightedAbcReductionWithDiscError : Prop :=
  PoleSumHeightBound → ZeroSumHeightBound → SubOneLogHeightBound → WeightedRadicalComparison → Uniform3 → WeightedAbcWithDiscriminantError

end ArithmeticCore.ProjectiveVanishingOrders
