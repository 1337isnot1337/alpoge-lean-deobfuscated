/- Reading edition
Defines a number field height bound using the logarithmic radical and normalized log
discriminant, together with uniform and computable versions.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

namespace StatementData

open NumberField Real Module

def SharpInequalityAt2 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical2 x + log |(discr F : ℝ)| / d) + C

def UniformNumberFieldAbc : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAt2 d ε C

def ComputableNumberFieldAbc : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, SharpInequalityAt2 d (1 / (n + 1)) (C d n)

end StatementData
