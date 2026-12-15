/- Reading edition
Defines a radical-type count for polynomial values in number fields, gap principle
statements with discriminant-dependent error, a field abc inequality, and an integer
radical lower bound for binary forms.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def truncCount2 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def PolynomialHeightBound2 (F : Type) [Field F] [NumberField F] (f : ℚ[X]) (ε C : ℝ) : Prop :=
  ∀ x : F, aeval x f ≠ 0 → ((f.natDegree : ℝ) - 1 - ε) * ht x ≤ truncCount2 f x + C

def PolynomialHeightBoundInDegree (f : ℚ[X]) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → PolynomialHeightBound2 F f ε (err (log |(discr F : ℝ)|))

def SeparableGapPrincipleUniform : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, PolynomialHeightBoundInDegree f d ε (fun L => A * (1 + L))

def UniformSeparablePolynomialHeightBound : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, PolynomialHeightBoundInDegree f d ε (fun L => L / d + C)

def FieldAbcHeightBound (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + ε) * logarithmicRadical2 x + C

def FieldGapPrincipleAll (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, PolynomialHeightBound2 F f ε C

def homogenizedEval2 (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)

def RadicalHeightBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * homogenizedEval2 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ)

end ArithmeticResults
