/- Reading edition
Defines Thue–Siegel admissibility for `n ≥ 1` using the binomial upper tail
`P[Bin(2n−1, 1/κ) ≥ n]`, with `κ ≥ 2` and `d` times the tail at most `1`. Defines a
separate Chernoff condition, but proves no implication from it to admissibility.
States, without proving, logarithmic coprime form-value bounds and Roth-type
approximation bounds, in existential-constant and computable-constant forms. Proves
three numerical examples: admissibility at `n = 2`, `d = 3`, `κ = 11/4`; the Chernoff
condition at `n = 15`, `d = 3`, `κ = 11/4`; and homogeneity, coprimality of `(5, 4)`,
and value `-3` for `x³ − 2y³`.
-/

import P.Roth.W.WeightedHomogeneousValueBounds

section

noncomputable section
namespace ArithmeticCore.WeightedFormValues
open MvPolynomial

def binomialUpperTail (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def ThueSiegelAdmissible (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * binomialUpperTail n (1 / κ) ≤ 1

def binaryPointSupNorm (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def SquarefreeHomogeneousForm (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def CoprimeFormValueLogBound (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → evalBinaryPoly F x y ≠ 0 → C * (1 + Real.log (binaryPolyCoeffL1Norm F)) ≤ Real.log (binaryPointSupNorm x y) →
    ((d : ℝ) - κ - β) * Real.log (binaryPointSupNorm x y) < Real.log |(evalBinaryPoly F x y : ℝ)|

def EffectiveCoprimeFormValueBound : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, ThueSiegelAdmissible n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → CoprimeFormValueLogBound d κ β C F

def CoprimeFormValueBoundWithConstant (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → CoprimeFormValueLogBound d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ComputableCoprimeFormValueBound : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ CoprimeFormValueBoundWithConstant fun n d t => C (n, d, t)

def ThueSiegelAdmissibleChernoff (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def CoprimeFormValueBoundWithConstantChernoff (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissibleChernoff n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → CoprimeFormValueLogBound d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def RothTypeApproximationBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (univariateCoeffL1Norm f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def EffectiveRothTypeApproximation : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RothTypeApproximationBound d ε C

def RothTypeApproximationWithConstant (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RothTypeApproximationBound d (1 / ((t : ℝ) + 1)) (C d t)

def ComputableRothTypeApproximation : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RothTypeApproximationWithConstant fun d t => C (d, t)

theorem thueSiegelAdmissible_two_three_example : ThueSiegelAdmissible 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [binomialUpperTail, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem thueSiegelChernoff_fifteen_three_example : ThueSiegelAdmissibleChernoff 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem cubeRootTwo_form_value_example :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ evalBinaryPoly (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [evalBinaryPoly]

end ArithmeticCore.WeightedFormValues
