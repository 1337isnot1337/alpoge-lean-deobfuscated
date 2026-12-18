/- Reading edition
Defines the enlarged variable type with a homogenizing variable and four auxiliary
variables per stage and factor pair, explicit scaling constants, weighted homogenization,
and the lowered integer polynomial system with integer numerator values, natural exponent
values, and real target exponents. No rational solution is proved here. The archive name
`factorVar` returns the homogenizing variable beyond the last stage, and `numeratorValue`
also holds evaluations, remainders, and quotients in its auxiliary slots.
-/

import P.Arithmetic.S.ScaledCongruenceVanishingCriteria

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open MvPolynomial

abbrev LiftedVar (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)

abbrev LiftedEqIdx (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def homogVar : LiftedVar ι φ s := Sum.inr (Sum.inl ())

def auxVar (j : Fin s) (f : φ) (a : Fin 4) : LiftedVar ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

def scaleFactor2 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def slackEpsilon (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def sizeBound (k : ℕ) : ℕ := 1000 * k ^ 8

def fourK (k : ℕ) : ℕ := 4 * k

def scaledWeight (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(scaleFactor2 n k : ℝ) * τ l⌉₊

def weightedDegree (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def homogenizeWith (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (LiftedVar ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (homogVar : LiftedVar ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

def baseExponent (n k : ℕ) : ℝ := (1 / (scaleFactor2 n k : ℝ) + slackEpsilon k) / fourK k

def targetExponent (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : LiftedVar ι φ s → ℝ
  | Sum.inl l => scaledWeight n k τ l * baseExponent n k
  | Sum.inr (Sum.inl _) => baseExponent n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (fourK k : ℝ)),
      weightedDegree (scaledWeight n k τ) (u j f) * baseExponent n k,
      (1 / 4 + slackEpsilon k) / fourK k,
      (1 / (scaleFactor2 n k : ℝ) + 2 * slackEpsilon k) / fourK k] : Fin 4 → ℝ) a

def shiftedGamma (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / fourK k

def factorVar (s : ℕ) (j : ℕ) (f : φ) : LiftedVar ι φ s :=
  if h : j < s then auxVar ⟨j, h⟩ f 0 else homogVar

def productValue [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

def denomExponent (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((scaleFactor2 n k : ℝ) * Real.log q)⌉₊

def evalNatLog (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

def numeratorValue (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    LiftedVar ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ evalNatLog q z u j f,
      ((q : ℤ) ^ denomExponent n k q J * (q : ℤ) ^ (evalNatLog q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ denomExponent n k q J * (q : ℤ) ^ (evalNatLog q z u j f + 1) -
        ((q : ℤ) ^ denomExponent n k q J * (q : ℤ) ^ (evalNatLog q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

def exponentValue (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    LiftedVar ι φ s → ℕ
  | Sum.inl l => denomExponent n k q J * scaledWeight n k τ l
  | Sum.inr (Sum.inl _) => denomExponent n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![evalNatLog q z u j f,
      denomExponent n k q J * weightedDegree (scaledWeight n k τ) (u j f),
      evalNatLog q z u j f + 1, denomExponent n k q J + 1] : Fin 4 → ℕ) a

def loweredSystem (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : LiftedEqIdx κ φ s → MvPolynomial (LiftedVar ι φ s) ℤ
  | Sum.inl i => homogenizeWith (scaledWeight n k τ) (weightedDegree (scaledWeight n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![homogenizeWith (scaledWeight n k τ) (weightedDegree (scaledWeight n k τ) (u j f)) (u j f) -
        X (auxVar j f 0) * X (auxVar j f 1),
      X (auxVar j f 2) * X homogVar + X (auxVar j f 3) * X (auxVar j f 0) - 1] :
      Fin 2 → MvPolynomial (LiftedVar ι φ s) ℤ) a

end

end ArithBounds.WeightedHomogenization
