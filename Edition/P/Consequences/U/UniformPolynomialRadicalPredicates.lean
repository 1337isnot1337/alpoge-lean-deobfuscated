/- Reading edition
Defines uniform radical inequalities for separable integer polynomials, their
homogenizations and number field evaluations, with several prescribed dependencies on
degree, coefficient bounds and discriminants.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField Real Polynomial StatementData

def HomogeneousRadicalWithDenominator (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * homogenizedEval2 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ)

def HomogeneousRadicalBound (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → homogenizedEval2 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (abcRadical (homogenizedEval2 f a b).natAbs : ℝ)

def IntegerEvaluationRadicalBound (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (abcRadical (f.eval m).natAbs : ℝ)

def NumberFieldPolynomialTransfer (D C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      AbcHeightAt F (1 / ((D f.natDegree H n : ℝ) + 1)) B →
        PolynomialHeightBound2 F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (B + C f.natDegree H n)

def LinearDiscriminantPolynomialBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    PolynomialHeightBoundInDegree (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => (A f.natDegree H d n : ℝ) * (1 + L))

def NormalizedDiscriminantPolyBound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    PolynomialHeightBoundInDegree (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => L / d + (C f.natDegree H d n : ℝ))

def NumberFieldHeightRadicalBound (F : Type) [Field F] [NumberField F] (K : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * logarithmicRadical2 x + K n

def FixedFieldPolynomialHeightBound (F : Type) [Field F] [NumberField F] (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    PolynomialHeightBound2 F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (C f.natDegree H n)

end ArithmeticResults
