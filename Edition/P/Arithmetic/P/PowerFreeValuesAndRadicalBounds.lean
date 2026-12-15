/- Reading edition
Defines power-free polynomial value counts, their Möbius density series, exceptional large
square divisors, products of translates and a logarithmic radical bound for homogenized
values.
-/

module
public import P.Arithmetic.S.SquarefreeFormWittConstraints
public import P.Consequences.G.GapPrincipleAndRadicalHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

def isPowerFree (k : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ n

open scoped Classical in
def powerFreeValueCount (f : ℤ[X]) (k X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | isPowerFree k (f.eval ((m : ℕ) : ℤ))}.card

def rootCountMod2 (f : ℤ[X]) (n : ℕ) : ℕ := {x ∈ Finset.range n | (n : ℤ) ∣ f.eval ((x : ℕ) : ℤ)}.card

def divisibleValueCount (f : ℤ[X]) (n X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card

def powerFreeDensitySeries (f : ℤ[X]) (k : ℕ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k

def hasLargePrimeSquareDivisor (f : ℤ[X]) (m : ℕ) : Prop :=
  f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ)

open scoped Classical in
def squarefreeValueCount2 (f : ℤ[X]) (X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | hasLargePrimeSquareDivisor f m}.card

def shiftedProduct (f : ℤ[X]) (S : Finset ℤ) : ℤ[X] := ∏ s ∈ S, f.comp (X + C s)

def LogRadicalHeightBound2 (n : ℕ) (δ A : ℝ) : Prop :=
  ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
    (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * ArithmeticResults.homogenizedEval2 g a b ≠ 0 →
      A * (1 + B) ≤ Real.log (max |(a : ℝ)| |(b : ℝ)|) →
        ((n : ℝ) - 1 - δ) * Real.log (max |(a : ℝ)| |(b : ℝ)|) ≤
          Real.log (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 g a b).natAbs)

end ArithmeticCore.PolynomialValues2
