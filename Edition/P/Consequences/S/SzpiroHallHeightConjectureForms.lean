/- Reading edition
States Hall, Szpiro, Faltings height, period, divisor count, and number field height
conjectures with exponent 1/(m+1) slack, and defines the explicit constants and index
shifts relating them.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

def szpiroIndex2 (m : ℕ) : ℕ := 36 * m + 40

def heightIndexShift (m : ℕ) : ℕ := 3 * m + 7

def HallConjecture (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C m * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + 1 / ((m : ℝ) + 1))

def PrimitiveCubeSquareAbc (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 → IsFourthSixthPrimitive x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C m * (weightedRadical x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def CurveSizeRadicalBound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      C m * (curveWeightedRadical W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def DiscriminantSzpiroBound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    (|W.Δ| : ℝ) ≤ C m * (curveWeightedRadical W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def BoundedCoefficientsByRadical (B : ℕ → ℕ) : Prop :=
  ∀ (X : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W → curveWeightedRadical W ≤ X →
    W.c₄.natAbs ≤ B X ∧ W.c₆.natAbs ≤ B X ∧ W.Δ.natAbs ≤ B X

def FaltingsHeightBound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    importedFaltingsHeightInt W ≤ (1 / 2 + 1 / ((m : ℝ) + 1)) * log (curveWeightedRadical W) + C m

def PeriodLowerBound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤
        C m * realPeriod (W.map (Int.castRingHom ℝ)) ∧
      ∀ L : PeriodPair, IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
        (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤ C m * ‖ω‖

def DivisorCountBound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C m * (curveWeightedRadical W : ℝ) ^ (1 / ((m : ℝ) + 1))

def FieldSzpiroBound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc2 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond2 W + A d m * (1 + log |(discr F : ℝ)|)

def FieldJHeightBound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv2 W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond2 W + A d m * (1 + log |(discr F : ℝ)|)

def ImportedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc2 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond2 W + log |(discr F : ℝ)| / d) + C d m

def importedJInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv2 W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond2 W + log |(discr F : ℝ)| / d) + C d m

def FieldNaiveHeightBound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight2 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond2 W + A d m * (1 + log |(discr F : ℝ)|)

def importedGeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight2 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond2 W + log |(discr F : ℝ)| / d) + C d m

def FieldFaltingsHeightBound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltingsHeight W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * logTameCond2 W + A d m * (1 + log |(discr F : ℝ)|)

def FieldFaltingsHeightDiscrTermBound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltingsHeight W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * (logTameCond2 W + log |(discr F : ℝ)| / d) + C d m

def GoodReductionJHeightBound (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), W.Δ ≠ 0 →
      (∀ v ∉ S, minDiscOrd2 v W = 0) →
        ht (jInv2 W) ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          B d * (1 + log |(discr F : ℝ)|)

def hallConstant (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex2 m)) 1 ^ 3

def szpiroConstant (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex2 m)) 1 ^ 7

def sizeConstant2 (K : ℕ → ℕ) (m : ℕ) : ℕ := 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex2 m)) 1 ^ 7

def coefficientBound (K : ℕ → ℕ) (X : ℕ) : ℕ := sizeConstant2 K 0 * X ^ 7

def faltingsConstant (K : ℕ → ℕ) (m : ℕ) : ℕ := 2 * max (K (heightIndexShift m)) 1 + 8

def periodConstant (K : ℕ → ℕ) (m : ℕ) : ℕ := 3888 * max (K (heightIndexShift m)) 1 ^ 2

def divisorCountConstant (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  (14 * m + 14) ^ 2 ^ (7 * m + 7) * sizeConstant2 K 0

def jHeightConstant (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * (A d (szpiroIndex2 m) + 12)

def szpiroFieldSharpConst2 (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex2 m) + 72

def faltingsFieldConstant (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * (A d (heightIndexShift m) + 12)

def faltingsFieldDiscrConstant (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * C d (heightIndexShift m) + 15

def goodReductionConstant (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := jHeightConstant A d 0

end ArithmeticResults
