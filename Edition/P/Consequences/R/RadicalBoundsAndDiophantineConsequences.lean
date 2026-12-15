/- Reading edition
Defines radical and height bounds, finiteness statements for curves and powerful integers,
and implications from polynomial radical estimates and various abc hypotheses.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences
public import P.Consequences.U.UniformAbcDiophantineConsequences
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def CubicDenominatorRadicalBound : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ ((1 : ℝ) / 2 - ε) ≤ (abcRadical b.natAbs : ℝ)

def CubicDenominatorSquareBound : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ (1 - ε) ≤ (b : ℝ) ^ 2

def CubicSIntegralFiniteness : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ S : Finset ℕ,
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ ∀ p ∈ t.2.1.natAbs.primeFactors, p ∈ S}.Finite

def CubicPowerfulDenominatorFiniteness : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ IsPowerful t.2.1}.Finite

def RadicalToCubicDenominatorRadical : Prop := RadicalHeightBound → CubicDenominatorRadicalBound

def RadicalToCubicDenominatorSquare : Prop := RadicalHeightBound → CubicDenominatorSquareBound

def RadicalToCubicSIntegralFiniteness : Prop := RadicalHeightBound → CubicSIntegralFiniteness

def RadicalToPowerfulDenominators : Prop := RadicalHeightBound → CubicPowerfulDenominatorFiniteness

def SuperellipticHeightBound2 : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m → ∀ ε > (0 : ℝ), ∃ C : ℝ,
      ∀ a b d y : ℤ, IsCoprime a b → homogenizedEval2 f a b ≠ 0 → d * y ^ m = homogenizedEval2 f a b →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m - ε) ≤
          C * |(d : ℝ)| ^ (1 - 1 / (m : ℝ))

def HyperellipticRationalFiniteness : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree →
    {p : ℚ × ℚ | p.2 ^ 2 = aeval p.1 f}.Finite

def TwistedPowerPairFiniteness : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ) (d : ℤ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m →
      {q : ℤ × ℤ | IsCoprime q.1 q.2 ∧ homogenizedEval2 f q.1 q.2 ≠ 0 ∧
        ∃ y : ℤ, d * y ^ m = homogenizedEval2 f q.1 q.2}.Finite

open Classical in
def SquarefreeTwistCountingBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree → ∀ ε > (0 : ℝ), ∃ C : ℝ,
    ∀ X : ℕ, 1 ≤ X →
      ((((Finset.Icc (-(X : ℤ)) X).filter fun d : ℤ => Squarefree d ∧
        ∃ a b y : ℤ, IsCoprime a b ∧ y ≠ 0 ∧ d * y ^ 2 = homogenizedEval2 f a b).card : ℕ) : ℝ) ≤
          C * (X : ℝ) ^ (2 / ((f.natDegree : ℝ) - 4) + ε)

def RadicalToMidpointSplitting : Prop := RadicalHeightBound → SuperellipticHeightBound2

def RadicalToHyperellipticFiniteness : Prop := RadicalHeightBound → HyperellipticRationalFiniteness

def RadicalToTwistedPowerFiniteness : Prop := RadicalHeightBound → TwistedPowerPairFiniteness

def RadicalToTwistCountingBound : Prop := RadicalHeightBound → SquarefreeTwistCountingBound

def consecutiveProduct (k n : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

def ConsecutiveProductRadicalBound : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ (abcRadical (consecutiveProduct k n) : ℝ)

def ConsecutiveProductLogLowerBound : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((k : ℝ) - 1 - ε) * log n / log 4 ≤ (largestPrimeFactor (consecutiveProduct k n) : ℝ)

def PowerfulConsecutiveProductFiniteness : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | 1 ≤ n ∧ IsPowerful (consecutiveProduct k n : ℤ)}.Finite

def PowerfulBinomialFiniteness : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | k ≤ n ∧ IsPowerful (n.choose k : ℤ)}.Finite

def RadicalToConsecutiveProductBound : Prop := RadicalHeightBound → ConsecutiveProductRadicalBound

def RadicalToConsecutiveLogBound : Prop := RadicalHeightBound → ConsecutiveProductLogLowerBound

def RadicalToPowerfulProducts : Prop := RadicalHeightBound → PowerfulConsecutiveProductFiniteness

def RadicalToPowerfulBinomials : Prop := RadicalHeightBound → PowerfulBinomialFiniteness

def EqualRadicalProgressionFiniteness : Prop :=
  ∀ k : ℕ, 5 ≤ k → {q : (ℕ × ℕ) × (ℕ × ℕ) | 0 < q.1.1 ∧ 0 < q.1.2 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧
    q.1.1.Coprime q.1.2 ∧ q.2.1.Coprime q.2.2 ∧ q.1 ≠ q.2 ∧
    ∀ i < k, abcRadical (q.1.1 + i * q.1.2) = abcRadical (q.2.1 + i * q.2.2)}.Finite

def RadicalToProgressionFiniteness : Prop := RadicalHeightBound → EqualRadicalProgressionFiniteness

def PolynomialAtPowersRadicalBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ a : ℕ, 2 ≤ a → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval ((a : ℤ) ^ n) ≠ 0 →
      c * (a : ℝ) ^ ((n : ℝ) * ((f.natDegree : ℝ) - ε)) ≤ (abcRadical (f.eval ((a : ℤ) ^ n)).natAbs : ℝ)

def PolynomialAtFactorialsRadicalBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval (n.factorial : ℤ) ≠ 0 →
      c * (n.factorial : ℝ) ^ ((f.natDegree : ℝ) - ε) ≤ (abcRadical (f.eval (n.factorial : ℤ)).natAbs : ℝ)

def PolynomialSUnitFiniteness : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ S : Finset ℕ,
    {x : ℤ | f.eval x ≠ 0 ∧ ∀ p ∈ (f.eval x).natAbs.primeFactors, p ∈ S}.Finite

def RadicalToPolynomialAtPowers : Prop := RadicalHeightBound → PolynomialAtPowersRadicalBound

def RadicalToPolynomialAtFactorials : Prop := RadicalHeightBound → PolynomialAtFactorialsRadicalBound

def RadicalToPolynomialSUnits : Prop := RadicalHeightBound → PolynomialSUnitFiniteness

def ExceptionalCubicIntegralPointBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ x y A B : ℤ, y ^ 2 = x ^ 3 + A * x + B → x * y * A * B ≠ 0 →
      MvPolynomial.eval ![y ^ 2, -x ^ 3, -(A * x), -B] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(A : ℝ)| ^ ((1 : ℝ) / 2)) (|(B : ℝ)| ^ ((1 : ℝ) / 3)) ^ (10 + ε)

def GeneralizedAbcToCubicPointBound : Prop := GeneralizedAbcConjecture → ExceptionalCubicIntegralPointBound

def BinaryRecurrenceRadicalBound (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α β a b : F, α ≠ 0 → β ≠ 0 → a ≠ 0 → b ≠ 0 → (∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) →
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, a * α ^ n + b * β ^ n ≠ 0 →
      (1 - ε) * n * ht (α / β) - C ≤
        (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F α = 1 ∧ v.valuation F β = 1 ∧
          v.valuation F a = 1 ∧ v.valuation F b = 1 ∧ v.valuation F (a * α ^ n + b * β ^ n) < 1),
            log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def InfinitelyManySimplePrimeDivisors (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α : F, α ≠ 0 → (∀ k : ℕ, 0 < k → α ^ k ≠ 1) →
    {v : HeightOneSpectrum (𝓞 F) | ∃ n : ℕ, 0 < n ∧ v.valuation F (α ^ n - 1) = WithZero.exp (-1 : ℤ)}.Infinite

def lucasSequence (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasSequence P Q (n + 1) - Q * lucasSequence P Q n

def PowerfulLucasTermFiniteness : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → Q ≠ 0 → P ^ 2 ≠ 0 → P ^ 2 ≠ Q → P ^ 2 ≠ 2 * Q → P ^ 2 ≠ 3 * Q →
    P ^ 2 ≠ 4 * Q → {n : ℕ | IsPowerful (lucasSequence P Q n)}.Finite

def NumberFieldAbcToRecurrenceRadical : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], FieldAbcHeightBound F → BinaryRecurrenceRadicalBound F

def NumberFieldAbcToSimplePrimes : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], FieldAbcHeightBound F → InfinitelyManySimplePrimeDivisors F

def UniformToPowerfulLucasFiniteness : Prop := Uniform3 → PowerfulLucasTermFiniteness

def MordellSIntegralHeightBound : Prop :=
  ∃ C : ℝ, ∀ (k : ℤ) (S : Finset ℕ) (a b c : ℤ), k ≠ 0 → (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 6 ∣ k) →
    (∀ p ∈ S, p.Prime) → 0 < b → IsCoprime a b → (∀ p ∈ b.natAbs.primeFactors, p ∈ S) →
      c ^ 2 = a ^ 3 + k * b ^ 6 →
        log (max |(a : ℝ)| ((b : ℝ) ^ 2)) ≤ C * (log (abcRadical k.natAbs) + ∑ p ∈ S, log (p : ℝ) + 1)

def ImpliesMordellSIntegralHeightBound : Prop := PrimitiveWeightedRadicalBound → MordellSIntegralHeightBound

end ArithmeticResults
