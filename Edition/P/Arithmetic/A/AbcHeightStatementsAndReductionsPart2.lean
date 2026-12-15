/- Reading edition
Defines log norms, log radicals of ideals, the map X ↦ 4X/(1+X)², explicit constants, and
Prop statements about heights, Minkowski elements, ideal decompositions and Bezout
relations, plus implications reducing later statements to earlier ones.
-/

import P.Arithmetic.H.HeightConductorEliminationFrameworkPart2

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def logNorm2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def logRadical {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def energy {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def complexQuadMap (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2

def cubicDegreeBound2 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def auxParamThreshold (d r : ℕ) : ℕ := 100 * (cubicDegreeBound2 d + (d + 1) * r ^ 4)

def DiscrLogAtLeastOne : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ onePlusLogAbsDiscriminant F

def LogHouseNormProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  logHouse (x * y) ≤ logHouse x + logHouse y ∧ logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 ∧ logHouse (-x) = logHouse x ∧ 0 ≤ logHouse x ∧
  (y ≠ 0 → logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y) ∧
  (x ≠ 0 → 0 ≤ logNorm2 x ∧ logNorm2 x ≤ finrank ℚ F * logHouse x) ∧ (x ≠ 0 → y ≠ 0 → logNorm2 (x * y) = logNorm2 x + logNorm2 y) ∧
  ∀ n : ℤ, logHouse (n : 𝓞 F) = integerLogHeight n ∧ logNorm2 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def MinkowskiIdealElement : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (onePlusLogAbsDiscriminant F) * t w

def HeightNormFormula : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * StatementData.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm2 c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def BoundedFractionRepresentation2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    logHouse c ≤ StatementData.ht X + onePlusLogAbsDiscriminant F ∧ logHouse a ≤ StatementData.ht X + onePlusLogAbsDiscriminant F + B ∧ logHouse (c - a) ≤ StatementData.ht X + onePlusLogAbsDiscriminant F + B + 1 ∧
    finrank ℚ F * (StatementData.ht X - B) ≤ logNorm2 c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * onePlusLogAbsDiscriminant F

def RadicalHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  logRadical (Ideal.span {a}) + logRadical (Ideal.span {c - a}) + logRadical (Ideal.span {c}) ≤
    finrank ℚ F * StatementData.logarithmicRadical2 ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)

def PowerFactorizationLogBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - logRadical I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def Split2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * onePlusLogAbsDiscriminant F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → logHouse (∏ j, u j ^ k j) ≤ logHouse y + (r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F) ∧
    (1 - 2 / (r : ℝ)) * logNorm2 y - logRadical (Ideal.span {y}) ≤ logNorm2 (∏ j, u j ^ (ex r j - 1))

def PowerTwistBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * onePlusLogAbsDiscriminant F ∧
    logHouse (y * ζ ^ r) ≤ logNorm2 y / finrank ℚ F + r * onePlusLogAbsDiscriminant F ∧ logHouse α ≤ logHouse y / r + finrank ℚ F * onePlusLogAbsDiscriminant F

def BezoutRelationBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + cubicDegreeBound2 (finrank ℚ F) * onePlusLogAbsDiscriminant F ∧
    logHouse s ≤ finrank ℚ F * logHouse c + cubicDegreeBound2 (finrank ℚ F) * onePlusLogAbsDiscriminant F

def DegreeEstimates : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  StatementData.ht (y + 1) ≤ StatementData.ht y + Real.log 2 ∧ StatementData.ht (2 * y) ≤ StatementData.ht y + Real.log 2 ∧
  StatementData.ht y⁻¹ = StatementData.ht y ∧ StatementData.ht (y ^ 2) = 2 * StatementData.ht y ∧ StatementData.ht (-y) = StatementData.ht y

def QuadMapHeightComparison : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * StatementData.ht X - 5 ≤ StatementData.ht (energy X) ∧ StatementData.ht (energy X) ≤ 2 * StatementData.ht X + 5

def QuadMapRadicalBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  StatementData.logarithmicRadical2 (energy X) ≤ StatementData.logarithmicRadical2 X + StatementData.ht X + 2

def IterateReturnBound : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖complexQuadMap^[i] z‖ →
  ‖complexQuadMap^[j] z‖ ≤ (2 : ℝ) * 16 ^ d

def Bounded2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  StatementData.logarithmicRadical2 x ≤ (1 - δ) * StatementData.ht x → 5 ≤ StatementData.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    StatementData.ht x ≤ StatementData.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * StatementData.ht X - (7 * finrank ℚ F + 5) ≤ StatementData.ht X - StatementData.logarithmicRadical2 X

def Construction3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * StatementData.ht X - (7 * finrank ℚ F + 5) ≤ StatementData.ht X - StatementData.logarithmicRadical2 X →
  (auxParamThreshold (finrank ℚ F) r : ℝ) * onePlusLogAbsDiscriminant F ≤ StatementData.ht X →
  ∃ z : AuxVar2 r → 𝓞 F, TranscendenceData (finrank ℚ F) r δ (StatementData.ht X) (auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F) z

def QuadHeightReduction : Prop := DegreeEstimates → QuadMapHeightComparison
def LargeDefectReduction : Prop := QuadMapHeightComparison → QuadMapRadicalBound → IterateReturnBound → Bounded2
def FractionRepresentationReduction : Prop := MinkowskiIdealElement → HeightNormFormula → LogHouseNormProperties → BoundedFractionRepresentation2
def SplitReduction : Prop := PowerFactorizationLogBound → MinkowskiIdealElement → LogHouseNormProperties → Split2
def PowerTwistReduction : Prop := MinkowskiIdealElement → LogHouseNormProperties → PowerTwistBound

end ArithmeticCore.F
