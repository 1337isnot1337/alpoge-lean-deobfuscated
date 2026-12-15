/- Reading edition
Defines explicit natural-number bound functions, polynomial and factorial in N, and the
Prop statements asserting each bound works for its estimate, then packages them into one
assembled height bound hypothesis.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import P.AbelianHeights.C.ComputableConeHeightBounds
public import P.AbelianHeights.A.AuxiliaryWittChartDegreeBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def homogenizationBound (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

def innerPowerBound (N : ℕ) : ℕ := 1 + N ^ 2 * (N + 1) ^ N

def cubicPowerBound (N : ℕ) : ℕ := 1 + N ^ 3 * innerPowerBound N

def discriminantGrowthBound (N : ℕ) : ℕ :=
  2 * N ^ 2 * (1 + cubicPowerBound N + N * (N ^ 2 + 1))

def shiftedSquareBound (N : ℕ) : ℕ := N + (N + 2) * (N + 2) + 1

def tripleSquareBound (N : ℕ) : ℕ := 3 * ((N + 2) * (N + 2))

def degreeProductBound (d : ℕ) : ℕ := 2 * d * (d + 1)

def factorialPowerBound3 (N : ℕ) : ℕ := ((N * (N - 1) / 2).factorial ^ N) ^ N

def factorialSumBound (N : ℕ) : ℕ :=
  N * degreeProductBound N + 2 * ((N * (N - 1) / 2).factorial ^ N + 1) + degreeProductBound N + 1

def degreeShiftBound (N : ℕ) : ℕ := degreeProductBound N + N + 3

def quadraticLinearBound (N : ℕ) : ℕ := N * N + 5 * N

def archimedeanSizeBound (N : ℕ) : ℕ := N ^ 3 * (N + 1) ^ N + N + 1

def integralityBound2 (N : ℕ) : ℕ := 2 * N * (N + 1)

def minpolyHeightBound (N : ℕ) : ℕ :=
  3 * (N + 1) + 39 * ((N + 1) * (N + 1) * (N + 1) * (N + 1))

def exponentialBound2 (N : ℕ) : ℕ := (N + 1) ^ N

def baseWeightBound2 (N : ℕ) : ℕ := 3 * N + N * N

def weightedSumBound (N : ℕ) : ℕ :=
  N * baseWeightBound2 N + N * (4 * baseWeightBound2 N)

def affineWeightBound (N a : ℕ) : ℕ := a * (N + 1) + (weightedSumBound N + N + 1)

def doubledWittDegreeBound (N a : ℕ) : ℕ := 2 * auxWittDegreeBound N N N N a * N

def combinedHeightBound3 (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

def squaredPowerBound (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

def powerQuadraticBound (N : ℕ) : ℕ := squaredPowerBound N * (1 + N + N * N)

def coefficientLinearBound (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

def chartSumBound (c N : ℕ) : ℕ := N + powerQuadraticBound N + coefficientLinearBound c N

def chartScaledBound (c N : ℕ) : ℕ := N + N * chartSumBound c N * (3 * N + 6)

def rankShift (N r : ℕ) : ℕ := 2 * N + r + 1

def primeScaledBound (N p r : ℕ) : ℕ := p * (N * N + 2 * rankShift N r)

def firstLiftBound (N p r : ℕ) : ℕ := (1 + N) * primeScaledBound N p r + N

def secondLiftBound (N p r : ℕ) : ℕ :=
  N * (N + 1) ^ (2 * N) + N * (2 * N * firstLiftBound N p r)

def thirdLiftBound (N p r : ℕ) : ℕ :=
  p * (N * secondLiftBound N p r + 2 * rankShift N r)

def baseLiftBound (N p b r : ℕ) : ℕ :=
  b * (N * (thirdLiftBound N p r + secondLiftBound N p r) + 2 * rankShift N r)

def totalLiftBound (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * rankShift N r) + primeScaledBound N p r + firstLiftBound N p r +
    thirdLiftBound N p r + baseLiftBound N p b r

def fourierCoefficientBound2 (FC : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1))

def chartCoefficientBound (F : ℕ → ℕ) (N : ℕ) : ℕ := (3 * N + 1) * (F N * (2 * N * N + 1))

def pairPolynomialBound (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

def linearOffsetBound (N c₀ : ℕ) : ℕ :=
  (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

def maxWithSelf (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

def assembledHeightBound (homogenized F₁ F₂ F₃ c₀ F₄ fAux gAux : ℕ → ℕ) (fSecondary gBound : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := maxWithSelf F₁ (maxWithSelf homogenized N)
  let M₃ := maxWithSelf F₃ (maxWithSelf F₂ M₁)
  let M₄ := maxWithSelf F₄ M₃
  let M₅ := max M₄ (fSecondary M₄ (c₀ M₃))
  2 * F₂ M₁ + fSecondary M₄ (c₀ M₃) + fAux M₅ + (2 * gAux M₅ * (a + a' + 1) + 1) +
    gBound M₅ (c₀ M₃) * (a + a' + 1)

def homogenizationBoundHolds : Prop := WeightHeightBoundWith homogenizationBound

def discriminantBoundHolds : Prop :=
  DiscriminantExtensionBoundWith discriminantGrowthBound

def shiftedSquareBoundHolds : Prop := ArchimedeanScalingExistsWith shiftedSquareBound

def tripleSquareBoundHolds : Prop := LocalUnitScalingExistsWith tripleSquareBound

def factorialBoundsHold : Prop :=
  SmallIndexPrimitiveElementWith factorialPowerBound3 factorialSumBound

def degreeShiftBoundHolds : Prop :=
  SeparatedPrimitiveElementWith degreeShiftBound

def quadraticBoundHolds : Prop := ArchimedeanBezoutWith quadraticLinearBound

def archimedeanBoundHolds : Prop := ConeCoordinateIntegralityWith archimedeanSizeBound

def integralityBoundHolds : Prop := PowerBasisCoefficientBoundWith integralityBound2

def minpolyHeightBoundHolds : Prop := MinpolyCoefficientHeightWith minpolyHeightBound

def exponentialBoundHolds : Prop := ThetaConeRealizationWith exponentialBound2

def auxNonvanishingBoundHolds : Prop :=
  auxiliaryPolynomialNonvanishing weightedSumBound (fun _ => 0) affineWeightBound

def wittDegreeBoundHolds : Prop := NormLiftPolyExistsWith doubledWittDegreeBound (fun _ _ => 0)

def coneHeightBoundHolds : Prop :=
  ∀ FP boundFn7 partitionValue boundSeq TranscendenceData : ℕ → ℕ, SeparatedPrimitiveElementWith FP → ArchimedeanScalingExistsWith boundFn7 →
    ArchimedeanBezoutWith partitionValue → ConeCoordinateIntegralityWith boundSeq → DiscriminantExtensionBoundWith TranscendenceData →
    ScaledChartExistsWith (ConeHeightBounds.bound FP boundFn7 partitionValue boundSeq TranscendenceData)

def combinedHeightBoundHolds : Prop :=
  ∀ b h : ℕ → ℕ, PowerBasisCoefficientBoundWith b → MinpolyCoefficientHeightWith h →
    ChartPresentationExistsWith (combinedHeightBound3 b h)

def chartScaledBoundHolds : Prop :=
  ∀ h : ℕ → ℕ, MinpolyCoefficientHeightWith h → GoodPrimeSetExistsWith fun N => chartScaledBound (h N) N

def liftBoundHolds : Prop :=
  ∀ c₀ boundSeq FP boundFn7 FS TranscendenceData : ℕ → ℕ, SmallIndexPrimitiveElementWith c₀ boundSeq → LocalUnitScalingExistsWith FP →
    PrimeIntegralBezoutWith boundFn7 → ConeCoordinateIntegralityWith FS → DiscriminantExtensionBoundWith TranscendenceData →
    LocalChartExistsWith c₀ fun N => totalLiftBound N (boundSeq N) (FP N) (boundFn7 N) (TranscendenceData N)

def fourierBoundHolds : Prop :=
  ∀ b h : ℕ → ℕ, PowerBasisCoefficientBoundWith b → MinpolyCoefficientHeightWith h →
    LocalPresentationBoundsWith fun N _ => fourierCoefficientBound2 h N

def chartCoefficientBoundHolds : Prop :=
  ∀ h : ℕ → ℕ, MinpolyCoefficientHeightWith h → ChartTransitionEncodingWith (chartCoefficientBound h)

def pairBoundHolds : Prop :=
  ∀ h : ℕ → ℕ, MinpolyCoefficientHeightWith h →
    ChartNormRatioHeightWith fun N => pairPolynomialBound (N, h N)

def linearOffsetBoundHolds : Prop := ChartNormRatioPrimeLowerWith linearOffsetBound

def explicitBoundAssembly : Prop :=
  ∀ (homogenized F₁ F₂ F₃ c₀ F₄ fAux gAux : ℕ → ℕ) (fSecondary gBound : ℕ → ℕ → ℕ),
    WeightHeightBoundWith homogenized → ScaledChartExistsWith F₁ → ChartPresentationExistsWith F₂ →
    GoodPrimeSetExistsWith F₃ → LocalChartExistsWith c₀ F₄ → LocalPresentationBoundsWith fSecondary →
    ChartTransitionEncodingWith fAux → RatioBezoutEncodingBound → ChartNormRatioHeightWith gAux → ChartNormRatioPrimeLowerWith gBound →
    ChartEncodingEquationValidity →
    MarkedPointHeightBoundsWith (fun n => 2 * (n + 1))
      (fun N _ a a' => assembledHeightBound homogenized F₁ F₂ F₃ c₀ F₄ fAux gAux fSecondary gBound N a a')

end ArithmeticCore.AbelianHeights2
