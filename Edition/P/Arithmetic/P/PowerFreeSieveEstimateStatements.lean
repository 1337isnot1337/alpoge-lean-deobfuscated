/- Reading edition
Formulates root counting, Möbius inversion, series truncation and exceptional divisor
estimates leading to a power-saving asymptotic for power-free polynomial values.
-/

module
public import P.Arithmetic.P.PowerFreeValuesAndRadicalBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

def PeriodicDivisibilityCountBound : Prop :=
  ∀ (f : ℤ[X]) (n X : ℕ), 1 ≤ n →
    |(divisibleValueCount f n X : ℝ) - X * rootCountMod2 f n / n| ≤ rootCountMod2 f n

def RootCountMultiplicative : Prop :=
  ∀ (f : ℤ[X]) (a b : ℕ), a.Coprime b → rootCountMod2 f (a * b) = rootCountMod2 f a * rootCountMod2 f b

def IntegralBezoutWithDerivative : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + w * derivative f = C D

def PrimeRootCountDegreeBound : Prop :=
  ∀ (f : ℤ[X]) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → rootCountMod2 f p ≤ f.natDegree

def PrimePowerRootCountBound : Prop :=
  ∀ (f u w : ℤ[X]) (D : ℤ), u * f + w * derivative f = C D → ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
    ∀ j : ℕ, 1 ≤ j → rootCountMod2 f (p ^ j) ≤ rootCountMod2 f p

def SquarefreePowerRootCountBound : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ k →
    ∃ C : ℕ, ∀ d : ℕ, Squarefree d → rootCountMod2 f (d ^ k) ≤ C * f.natDegree ^ d.primeFactors.card

def PrimeFactorExponentialBound : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (r : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε

open scoped Classical in
def PowerFreeMoebiusIdentity : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 → n.natAbs ≤ B →
    ∑ d ∈ Finset.Icc 1 B with ((d : ℕ) : ℤ) ^ k ∣ n, ArithmeticFunction.moebius d = if isPowerFree k n then 1 else 0

open scoped Classical in
def SquarefreePowerDivisorCountBound : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 →
    {d ∈ Finset.Icc 1 B | Squarefree d ∧ ((d : ℕ) : ℤ) ^ k ∣ n}.card ≤ 2 ^ n.natAbs.primeFactors.card

def IntermediateSmoothDivisor : Prop :=
  ∀ d Y Z : ℕ, 1 ≤ Y → Y < d → (∀ p ∈ d.primeFactors, p ≤ Z) → ∃ e, e ∣ d ∧ Y < e ∧ e ≤ Y * Z

def PowerSumTailBound : Prop :=
  ∀ s : ℝ, 1 < s → ∃ C : ℝ, ∀ Y Z : ℕ, 1 ≤ Y → ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ C * (Y : ℝ) ^ (1 - s)

def PowerFreeDensityTailBound : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (C ε : ℝ), 2 ≤ k → 0 < ε → ε < 1 →
    (∀ d : ℕ, Squarefree d → (rootCountMod2 f (d ^ k) : ℝ) ≤ C * (d : ℝ) ^ ε) →
      ∃ C' : ℝ, ∀ Y : ℕ, 1 ≤ Y →
        |powerFreeDensitySeries f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k| ≤
          C' * (Y : ℝ) ^ (1 + ε - k)

open scoped Classical in
def PowerFreeCountTruncationBound : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k → f ≠ 0 →
    |(powerFreeValueCount f k X : ℝ) - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * divisibleValueCount f (d ^ k) X| ≤
      Y * f.natDegree + ∑ m ∈ Finset.Icc 1 X with
        (f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)),
        (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card

open scoped Classical in
def LargePowerDivisorCountBound : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 2 ≤ k → 1 ≤ Y →
    {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)}.card ≤
      squarefreeValueCount2 f X + ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, divisibleValueCount f (e ^ 2) X

def MoebiusCountErrorBound : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * divisibleValueCount f (d ^ k) X -
        X * ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k| ≤
      ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (rootCountMod2 f (d ^ k) : ℝ)

def PowerFreeAsymptoticOfBadCount : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 2 ≤ k → 0 < η → η ≤ 1 / 8 →
    (∃ C : ℝ, ∀ X : ℕ, (squarefreeValueCount2 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ C : ℝ, ∀ X : ℕ, |(powerFreeValueCount f k X : ℝ) - powerFreeDensitySeries f k * X| ≤ C * (X : ℝ) ^ (1 - η / 2)

open scoped Classical in
def SeparatedTripleDensityBound : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∃ C : ℝ, ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

end ArithmeticCore.PolynomialValues2
