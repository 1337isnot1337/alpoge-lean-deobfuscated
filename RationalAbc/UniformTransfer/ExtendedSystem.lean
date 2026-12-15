import RationalAbc.UniformTransfer

/-!
# The extended system behind the pointwise transfer

Uniform prime selection is first proved for a simpler problem. Its input
is a list of factor values, not polynomials. Its conclusion lets the
caller choose the point, but only modulo a power of the selected prime
and after dividing by powers of an auxiliary prime q.

To reach the original problem, each factor polynomial u j f gets four new
coordinates and two new relations. The first coordinate stores its value
at z. The second stores the largest power of q at most that value. The
remaining two record a division with remainder. Together with the
homogenizing coordinate they satisfy c · h + d · v = 1, the relation
that scales the value against a power of q. This identity does not make
v a unit modulo the selected prime p. Instead p avoids v because p does
not divide q times the extended modulus, which contains the product of
all factor values. One more coordinate homogenizes the polynomials with
respect to rounded weights.

This file only states the data, P.M44798 lines 8–85. The index types
and size bound are in the uniform transfer module.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M35199 · lines 18–24
-- The hypotheses of prime selection at height J and coefficient bound Q.
def SelectionInput {ι κ φ : Type} [Fintype φ] (s k Q : ℕ) (J : ℝ)
    (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, PolynomialBound k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, PolynomialBound k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        integerLogHeight (eval z (u j f)) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (integerLogHeight (eval z (u j f)) / J))

section
variable {ι κ φ : Type} {s : ℕ}

-- Project 11 · P.M44798 · lines 15–18
-- The homogenizing coordinate and coordinate a of factor f at stage j.
def homogenizingVariable : ExtendedVariables ι φ s := Sum.inr (Sum.inl ())

def factorVariable (j : Fin s) (f : φ) (a : Fin 4) : ExtendedVariables ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

-- Project 11 · P.M44798 · lines 20–26 · adapted
-- The rounding denominator, a small slack and the height scale.
-- The size bound on line 24 is extendedSize.
def weightDenominator (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def weightSlack (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def heightScale (k : ℕ) : ℕ := 4 * k

-- Project 11 · P.M44798 · lines 28–34
-- Round each weight up to an integer multiple of 1 / weightDenominator.
-- Homogenize U for the rounded weights by a power of the new variable.
def roundedWeight (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(weightDenominator n k : ℝ) * τ l⌉₊

def maxWeight (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def homogenize (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (ExtendedVariables ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (homogenizingVariable : ExtendedVariables ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

-- Project 11 · P.M44798 · lines 36–49
-- The weights and thresholds of the extended problem, at height 4kJ.
def unitWeight (n k : ℕ) : ℝ := (1 / (weightDenominator n k : ℝ) + weightSlack k) / heightScale k

def extendedWeights (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : ExtendedVariables ι φ s → ℝ
  | Sum.inl l => roundedWeight n k τ l * unitWeight n k
  | Sum.inr (Sum.inl _) => unitWeight n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (heightScale k : ℝ)),
      maxWeight (roundedWeight n k τ) (u j f) * unitWeight n k,
      (1 / 4 + weightSlack k) / heightScale k,
      (1 / (weightDenominator n k : ℝ) + 2 * weightSlack k) / heightScale k] : Fin 4 → ℝ) a

def extendedThreshold (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / heightScale k

-- The first new coordinate of each active factor carries its value.
def factorSlot (s : ℕ) (j : ℕ) (f : φ) : ExtendedVariables ι φ s :=
  if h : j < s then factorVariable ⟨j, h⟩ f 0 else homogenizingVariable

-- Project 11 · P.M44798 · lines 51–52
-- M times all factor values, so that q avoids each of them.
def extendedModulus [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

-- Project 11 · P.M44798 · lines 54–57
-- The common q-adic exponent, and ⌊log_q v⌋ for a positive factor value v,
-- which is one less than its number of q-adic digits.
def exponentScale (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((weightDenominator n k : ℝ) * Real.log q)⌉₊

def factorDigits (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

-- Project 11 · P.M44798 · lines 59–68
-- The new coordinates: the value v, the power q^d below it, and the
-- remainder and quotient of q^(E + d + 1) by v.
def extendedPoint (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ExtendedVariables ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ factorDigits q z u j f,
      ((q : ℤ) ^ exponentScale n k q J * (q : ℤ) ^ (factorDigits q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ exponentScale n k q J * (q : ℤ) ^ (factorDigits q z u j f + 1) -
        ((q : ℤ) ^ exponentScale n k q J * (q : ℤ) ^ (factorDigits q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

-- Project 11 · P.M44798 · lines 70–76
-- The exponents e of the denominators q^e in the rational point y / q^e.
-- They describe denominators and need not divide the coordinates.
def extendedExponents (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ExtendedVariables ι φ s → ℕ
  | Sum.inl l => exponentScale n k q J * roundedWeight n k τ l
  | Sum.inr (Sum.inl _) => exponentScale n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![factorDigits q z u j f,
      exponentScale n k q J * maxWeight (roundedWeight n k τ) (u j f),
      factorDigits q z u j f + 1, exponentScale n k q J + 1] : Fin 4 → ℕ) a

-- Project 11 · P.M44798 · lines 78–85
-- Homogenize the old relations. For each factor, the first new relation
-- says the homogenized factor is the product of the first two coordinates.
-- The second is the division identity c · h + d · v = 1.
def extendedRelations (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : ExtendedRelations κ φ s → MvPolynomial (ExtendedVariables ι φ s) ℤ
  | Sum.inl i => homogenize (roundedWeight n k τ) (maxWeight (roundedWeight n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![homogenize (roundedWeight n k τ) (maxWeight (roundedWeight n k τ) (u j f)) (u j f) -
        X (factorVariable j f 0) * X (factorVariable j f 1),
      X (factorVariable j f 2) * X homogenizingVariable + X (factorVariable j f 3) * X (factorVariable j f 0) - 1] :
      Fin 2 → MvPolynomial (ExtendedVariables ι φ s) ℤ) a

end

end RationalAbcReading.UniformTransfer
