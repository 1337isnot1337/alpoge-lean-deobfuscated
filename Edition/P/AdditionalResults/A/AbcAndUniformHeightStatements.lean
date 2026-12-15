/- Reading edition
States the abc conjecture via radicals, its effective version with computable constants,
and uniform number field height bounds against a conductor term and the discriminant,
including effective and fixed-ε variants.
-/

import P.Auxiliary.A.AbcConjectureStatement

section

namespace StatementData

open NumberField Height IsDedekindDomain Real Module

def naturalRadical2 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt2 (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical2 (a * b * c) : ℝ) ^ (1 + ε)

def AbcConjecture : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt2 ε K

def EffectiveAbc : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt2 (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical2 (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def FieldInequalityAt (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * logarithmicRadical2 x + A * (1 + log |(discr F : ℝ)|)

def UniformAbcAt (ε : ℝ) : Prop := ∀ d, ∃ A, FieldInequalityAt d ε A

def Uniform3 : Prop := ∀ ε > 0, UniformAbcAt ε

def EffectiveUniformAbc : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (A d n)

def WeakEffectiveUniformAbc : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, FieldInequalityAt d ε (A d)

end StatementData
