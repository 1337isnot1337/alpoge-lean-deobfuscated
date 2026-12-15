/- Reading edition
States the reduction chains by which a polynomial abc bound implies an asymptotic for
squarefree values of separable integer polynomials and infinitely many primes with
squarefree polynomial value.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants
public import P.Consequences.G.GapPrincipleAndRadicalHeightStatements
public import P.Consequences.P.PowerFreeValuesConditionalFramework

@[expose] public section

namespace ArithmeticResults.SquarefreeValues

open StatementData Real Filter Topology Polynomial

def polynomialAbcBound : Prop :=
  ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * homogenizedEval2 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ H ^ A * (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ)

open Classical in
noncomputable def squarefreeValueCount (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card

def squarefreeValuesAsymptotic : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    |(squarefreeValueCount f X : ℝ) - powerFreeDensity3 f 2 * X| ≤ C * (X : ℝ) ^ (1 - η)

def noFixedSquareDivisor (f : ℤ[X]) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)

def infinitelyManySquarefreePrimeValues : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → noFixedSquareDivisor f →
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def polyAbcImpliesBaseClaim : Prop := polynomialAbcBound → RadicalHeightBound

def polyAbcImpliesSquarefreeAsymptotic : Prop := polynomialAbcBound → squarefreeValuesAsymptotic

def polyAbcImpliesSquarefreePrimes : Prop := polynomialAbcBound → infinitelyManySquarefreePrimeValues

def hasLargeSquareDivisor (f : ℤ[X]) (X : ℝ) (m : ℤ) : Prop :=
  ∃ d : ℕ, Squarefree d ∧ X ^ (1 / 2 : ℝ) < d ∧ (d : ℤ) ^ 2 ∣ f.eval m

def noThreeCloseLargeSquare : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ (l : ℕ) (X₀ : ℝ),
    ∀ X : ℝ, X₀ ≤ X → ∀ m₁ m₂ m₃ : ℤ, X ≤ m₁ → m₁ + l < m₂ → m₂ + l < m₃ → (m₃ : ℝ) ≤ 2 * X →
      ((m₃ - m₁ : ℤ) : ℝ) ≤ X ^ η →
        ¬ (hasLargeSquareDivisor f X m₁ ∧ hasLargeSquareDivisor f X m₂ ∧ hasLargeSquareDivisor f X m₃)

def polyAbcImpliesNoThreeClose : Prop := polynomialAbcBound → noThreeCloseLargeSquare

open Classical in
noncomputable def largeSquareCountDyadic (f : ℤ[X]) (X : ℝ) : ℕ :=
  ((Finset.Icc ⌈X⌉ ⌊2 * X⌋).filter fun m : ℤ => hasLargeSquareDivisor f X m).card

def largeSquareDyadicBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    (largeSquareCountDyadic f X : ℝ) ≤ C * X ^ (1 - η)

def noThreeCloseImpliesDyadic : Prop := noThreeCloseLargeSquare → largeSquareDyadicBound

open Classical in
noncomputable def largeSquareCount (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => hasLargeSquareDivisor f X m).card

def largeSquareCountBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (largeSquareCount f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

def dyadicImpliesFullBound : Prop := largeSquareDyadicBound → largeSquareCountBound

def rootCountSmall : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ d : ℕ, Squarefree d →
    (rootCountMod f (d ^ 2) : ℝ) ≤ C * (d : ℝ) ^ ε

open Classical in
def congruenceCountError : Prop :=
  ∀ (f : ℤ[X]) (q X : ℕ), 1 ≤ q →
    |(((Finset.Icc 1 X).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card : ℝ) -
        (rootCountMod f q : ℝ) * X / q| ≤ rootCountMod f q

def singularSeriesTruncation : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ 2) / (d : ℝ) ^ 2 -
        powerFreeDensity3 f 2| ≤ C * (Y : ℝ) ^ (-(1 / 2 : ℝ))

def DivisorCountSubpowerBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε

def sieveAssemblyImpliesAsymptotic : Prop :=
  rootCountSmall → congruenceCountError → largeSquareCountBound → singularSeriesTruncation → DivisorCountSubpowerBound →
    squarefreeValuesAsymptotic

open Classical in
def primesInProgressionLogBound : Prop :=
  ∀ l : ℕ, l.Prime → ∀ a : ℤ, IsCoprime a l → ∀ X : ℕ, 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD (l : ℤ) ^ 2]),
        Real.log p ≤ ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (Real.log ((l : ℝ) ^ 2) + 5) + Real.log X

open Classical in
def primeLargeSquareLogBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z X : ℕ, 2 ≤ z → 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p : ℕ => p.Prime ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ l ^ 2 ≤ X ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)),
      Real.log p ≤ C * ((X : ℝ) * Real.log z / z + Real.sqrt X * Real.log X + 1)

def progressionImpliesPrimeTail : Prop := primesInProgressionLogBound → primeLargeSquareLogBound

open Classical in
noncomputable def primeLogDirichlet (S : ℕ → Prop) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ S p then Real.log p / (p : ℝ) ^ s else 0

def primeTailDirichletBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z : ℕ, 2 ≤ z → ∃ C' : ℝ,
    ∀ s : ℝ, 1 < s → s ≤ 2 →
      primeLogDirichlet (fun p => ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)) s ≤
        C * (Real.log z / z) / (s - 1) + C'

def tailImpliesDirichletBound : Prop := primeLargeSquareLogBound → largeSquareCountBound → primeTailDirichletBound

open Classical in
def localSieveDensityPositive : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → noFixedSquareDivisor f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, c₀ * (Nat.totient (primorialPower 2 z) : ℝ) ≤
      (((Finset.range (primorialPower 2 z)).filter fun a : ℕ => a.Coprime (primorialPower 2 z) ∧
        ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (a : ℤ))).card : ℝ)

def sievedPrimeDirichletLower : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → noFixedSquareDivisor f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      c₀ / (s - 1) - C ≤
        primeLogDirichlet (fun p => ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (p : ℤ))) s

def densityImpliesDirichletLower : Prop := localSieveDensityPositive → sievedPrimeDirichletLower

def dirichletBoundsImplyInfinite : Prop :=
  primeTailDirichletBound → sievedPrimeDirichletLower → infinitelyManySquarefreePrimeValues

theorem squarefree_asymptotic_of_abc (hC : polyAbcImpliesNoThreeClose)
    (hD : noThreeCloseImpliesDyadic) (hL : dyadicImpliesFullBound) (hR : rootCountSmall)
    (hK : congruenceCountError) (hP : singularSeriesTruncation) (hT : DivisorCountSubpowerBound)
    (hA : sieveAssemblyImpliesAsymptotic) : polyAbcImpliesSquarefreeAsymptotic :=
  fun hM => hA hR hK (hL (hD (hC hM))) hP hT

theorem squarefree_primes_of_abc (hC : polyAbcImpliesNoThreeClose)
    (hD : noThreeCloseImpliesDyadic) (hL : dyadicImpliesFullBound) (hInput72 : primesInProgressionLogBound)
    (hMid : progressionImpliesPrimeTail) (hB : tailImpliesDirichletBound) (hS : localSieveDensityPositive)
    (hTransfer66 : densityImpliesDirichletLower) (hF : dirichletBoundsImplyInfinite) :
    polyAbcImpliesSquarefreePrimes :=
  fun hM => hF (hB (hMid hInput72) (hL (hD (hC hM)))) (hTransfer66 hS)

end ArithmeticResults.SquarefreeValues
