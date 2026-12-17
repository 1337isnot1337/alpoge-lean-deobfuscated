/- Reading edition
States, without proving, height-bound propositions for vanishing exponential sums and
auxiliary estimates. These cover a ratio-height bound for a vanishing sum, a
non-torsion height lower bound, integer-evaluation and coordinate height bounds, and a
logarithmic inequality. It also defines a natural-number constant formula from two
parameter functions together with `n`, `e`, and `d`. No theorem here shows that the
constant bounds an exponent.
-/

module
public import P.Roth.B.BivariateExponentGapStatements
public import P.Roth.L.LinearFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def VanishingSumRatioHeightBound (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (m : ℕ) (c β : Fin m → K) (k : ℤ), (∀ l, β l ≠ 0) → c ≠ 0 → ∑ l, c l * β l ^ k = 0 →
      ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧
        |(k : ℝ)| * formHeight2 ![β i / β j] ≤
          2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (formHeight2 ![c l] + formHeight2 ![β l]) +
            maxConstantUpTo A m d * (1 + Real.log |(discr K : ℝ)|)

def NonTorsionHeightLowerBound (discBound : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d → ∀ γ : K, γ ≠ 0 →
    (∀ m : ℕ, 0 < m → γ ^ m ≠ 1) → 1 ≤ (discBound d : ℝ) * formHeight2 ![γ]

def IntegerEvalHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (P : Polynomial K), P.natDegree ≤ e → ∀ k : ℤ,
    formHeight2 ![P.eval (k : K)] ≤ formHeight2 (fun j : Fin (e + 1) => P.coeff j) +
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1)

def CoordinateFormHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (α : Fin n → K) (l : Fin n), formHeight2 ![α l] ≤ formHeight2 α

def LogarithmicInequalityBound : Prop :=
  ∀ u a b : ℝ, 0 ≤ u → 0 ≤ b → u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2

def exponentialZeroBoundConstant (A : ℕ → ℕ → ℕ → ℕ) (discBound : ℕ → ℕ) (n e d : ℕ) : ℕ :=
  2 * discBound d * (2 * (n ^ 2 + 2) * (n + 1 + n * e) + maxConstantUpTo A n d) + (discBound d * (2 * (n ^ 2 + 2) * n * e)) ^ 2

end ArithmeticCore.Roth2.Subspace2
