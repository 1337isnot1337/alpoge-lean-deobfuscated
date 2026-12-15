/- Reading edition
Defines the augmented tuple for a unit equation, states height and radical estimates for
it and primitive integer tuples, and specifies associated constants.
-/

module
public import P.Roth.L.LinearFormReductionStatements
public import P.Roth.S.SubspaceAndRadicalBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def augmentedUnitEquation (a x : Fin n → K) : Fin (n + 1) → K := Fin.cons (-1) fun i => a i * x i

def UnitEquationHeightRadicalReduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (T : Finset (FinitePlace K)) (a x : Fin n → K),
    (∀ i, isUnitOutside T (x i)) → ∑ i, a i * x i = 1 →
    (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      NoVanishingSubsum (augmentedUnitEquation a x) ∧
      logRadical2 (augmentedUnitEquation a x) ≤ Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight2 a ∧
      formHeight2 x ≤ absoluteLogProjectiveHeight (augmentedUnitEquation a x) + n * formHeight2 a

def SingleTermUnitEquationHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a x : Fin 1 → K), a 0 * x 0 = 1 → formHeight2 x ≤ formHeight2 a

def PrimitiveIntegerHeightRadicalBounds : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) →
    absoluteLogProjectiveHeight (fun i => (a i : ℚ)) = Real.log (intSupNorm a) ∧
    logRadical2 (fun i => (a i : ℚ)) ≤ Real.log (primeRadical (∏ j, (a j).natAbs)) ∧
    (1 : ℝ) ≤ primeRadical (∏ j, (a j).natAbs) ∧ ∀ i, |(a i : ℝ)| ≤ intSupNorm a

def PrimitivePairAndDiscriminantFacts : Prop :=
  (∀ a : Fin 2 → ℤ, a 0 + a 1 = 0 → Finset.univ.gcd a = 1 → ∀ i, |a i| = 1) ∧
    Real.log |(discr ℚ : ℝ)| = 0

def unitEquationBoundConstant (A : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  A n d 0 + (n.choose 2 + 1) * (2 * n + 1) + n + 1

def integerRadicalBoundConstant (A : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * A n 1 0 + n.choose 2 + 1

end ArithmeticCore.Roth2.Subspace2
