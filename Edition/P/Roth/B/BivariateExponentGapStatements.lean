/- Reading edition
Defines basic height inequalities, existence of minimal vanishing subsums, and a statement
bounding the height of a ratio of monomials in a vanishing two-variable exponential sum by
explicit constants.
-/

module
public import P.Roth.U.UniformDiophantineBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def HeightProperties : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ a b : K, formHeight2 ![a * b] ≤ formHeight2 ![a] + formHeight2 ![b]) ∧
    (∀ (a : K) (i : ℤ), a ≠ 0 → formHeight2 ![a ^ i] = |(i : ℝ)| * formHeight2 ![a]) ∧
    (∀ a b : K, formHeight2 ![a + b] ≤ formHeight2 ![a] + formHeight2 ![b] + Real.log 2) ∧
    (∀ (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 → formHeight2 ![x i / x j] ≤ absoluteLogProjectiveHeight x) ∧
    (∀ a : K, a ≠ 0 → (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight2 ![a])

def MinimalVanishingSubsum : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (y : Fin k → K), ∑ i, y i = 0 → y ≠ 0 →
    ∃ I : Finset (Fin k), 2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧
      ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def hUControl {K : Type} [Field K] [NumberField K] (u v : K) : ℝ := logRadical2 ![1, u, v]

def maxConstantUpTo (A : ℕ → ℕ → ℕ → ℕ) (k d : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def BivariateExponentGapBound (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (k : ℕ) (u v : K), u ≠ 0 → v ≠ 0 → ∀ (e : Fin k → ℤ × ℤ), Function.Injective e →
    ∀ c : Fin k → K, c ≠ 0 → ∑ m, c m * u ^ (e m).1 * v ^ (e m).2 = 0 →
      ∃ m m', m ≠ m' ∧
        formHeight2 ![u ^ ((e m).1 - (e m').1) * v ^ ((e m).2 - (e m').2)] ≤
          ((k : ℝ) ^ 2 / 2) * hUControl u v + ((k : ℝ) ^ 3 + 1) * absoluteLogProjectiveHeight c +
            maxConstantUpTo A k d * (1 + Real.log |(discr K : ℝ)|)

def ExplicitConstantImpliesGapBound : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, UniformZeroSumRadicalBound A → BivariateExponentGapBound A

end ArithmeticCore.Roth2.Subspace2
