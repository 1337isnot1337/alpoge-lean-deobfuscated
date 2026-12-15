/- Reading edition
Defines explicit statements for integral and S-integral multiples of points and primitive
divisors on short Weierstrass curves, with computable constants, and implications deriving
them from abc-type or height-bound hypotheses.
-/

module
public import P.Consequences.E.EffectiveEllipticConstantsCatalog
public import P.Consequences.E.EllipticIntegralityAndPrimitiveDivisors
public import P.Consequences.A.AbcConsequenceStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real Polynomial

def CubicFormRadicalBound (E : ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 3 → ∀ H : ℝ, 2 ≤ H →
    (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b → b * homogenizedEval2 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((3 : ℝ) - 1 - 1 / 16) ≤
        H ^ (E : ℝ) * (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ)

def IntegralMultipleIndexBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → ∀ P : ShortCurvePoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, hasIntegralX (n • P) → n.natAbs ≤ N

def SIntegralMultipleBound (C : ℕ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → ∀ P : ShortCurvePoint A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), IsSIntegralPoint S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / shortCurveHeight A B)

def PrimitiveDivisorThreshold (N : ℕ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → ∀ P : ShortCurvePoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ xDenominator (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDenominator (m • P)

def integralMultipleConstant (K c : ℕ) : ℕ := (c + heightDiffConstant) * heightDenominator K

def sIntegralMultipleConstant (K c : ℕ) : ℕ := (7 * c + heightDiffConstant) * heightDenominator K

def primitiveDivisorConstant (K E : ℕ) : ℕ := 2 * (8 * heightDenominator K * (2 * E + 20) + 1) + 1

def IntegralMultipleBoundOfAbc : Prop :=
  ∀ K c : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → IntegralPointHeightBound c →
    IntegralMultipleIndexBound (integralMultipleConstant K c)

def SIntegralMultipleBoundOfAbc : Prop :=
  ∀ K c : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → SuperellipticHeightBoundAt 1 3 {2} c →
    SIntegralMultipleBound (sIntegralMultipleConstant K c)

def PrimitiveDivisorOfAbc : Prop :=
  ∀ K E : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → CubicFormRadicalBound E →
    PrimitiveDivisorThreshold (primitiveDivisorConstant K E)

def ExplicitConstantsComputable : Prop :=
  Computable₂ integralMultipleConstant ∧ Computable₂ sIntegralMultipleConstant ∧
    Computable₂ primitiveDivisorConstant

def SIntegralXHeightBound (c : ℝ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + shortCurveHeight A B + ∑ p ∈ S, Real.log p)

def DenominatorRadicalHeightBound (ε C : ℝ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (abcRadical x.den) + C * shortCurveHeight A B

def IntegralMultipleOfHeightBounds : Prop :=
  ∀ c D : ℕ, CanonicalHeightProperties3 → HeightDifferenceBound heightDiffConstant → CanonicalHeightLowerBound (1 / (D : ℝ)) →
    IntegralPointHeightBound c → IntegralMultipleIndexBound ((c + heightDiffConstant) * D)

def SIntegralHeightOfSuperelliptic : Prop :=
  ∀ c : ℕ, SuperellipticHeightBoundAt 1 3 {2} c → SIntegralXHeightBound (2 * c)

def SIntegralMultipleOfHeightBounds : Prop :=
  ∀ c D : ℕ, CanonicalHeightProperties3 → HeightDifferenceBound heightDiffConstant →
    SIntegralXHeightBound (2 * c) → CanonicalHeightLowerBound (1 / (D : ℝ)) →
      SIntegralMultipleBound ((7 * c + heightDiffConstant) * D)

def RadicalBoundOfCubicForm : Prop :=
  ∀ E : ℕ, DenominatorIsSquare → CubicFormRadicalBound E → DenominatorRadicalHeightBound (1 / 16) (E + 2)

def PrimitiveDivisorOfHeightBounds : Prop :=
  ∀ D E : ℕ, CanonicalHeightProperties3 → HeightDifferenceBound heightDiffConstant →
    DenominatorRadicalHeightBound (1 / 16) (E + 2) → RadicalSquareDividesProduct → PrimeFactorSumBounds →
      CanonicalHeightLowerBound (1 / (D : ℝ)) →
        PrimitiveDivisorThreshold (2 * (8 * D * (2 * E + 20) + 1) + 1)

end ArithmeticResults
