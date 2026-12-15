/- Reading edition
Defines two discriminant variants each of weighted abc, elliptic j-invariant height bounds
and minimal discriminant bounds in terms of conductor exponents.
-/

module
public import P.Arithmetic.W.WeightedRadicalsAndReductionInvariants

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField Real Module StatementData

def UniformWeightedAbc : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * (weightedLogRadical a b c x + log |(discr F : ℝ)| / d) + C

def WeightedAbcWithDiscriminantError : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * weightedLogRadical a b c x + A * (1 + log |(discr F : ℝ)|)

def UniformJHeightBound : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * (conductorHeight2 W + log |(discr F : ℝ)| / d) + C

def JHeightBoundWithDiscriminantError : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * conductorHeight2 W + A * (1 + log |(discr F : ℝ)|)

def UniformMinimalDiscriminantBound : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => minimalDiscriminantOrder v W).Finite ∧
        normalizedLogMinimalDiscriminant W ≤ (6 + ε) * (normalizedLogConductor W + log |(discr F : ℝ)| / d) + C

def MinimalDiscriminantBoundWithDiscError : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => minimalDiscriminantOrder v W).Finite ∧
        normalizedLogMinimalDiscriminant W ≤ (6 + ε) * normalizedLogConductor W + A * (1 + log |(discr F : ℝ)|)

end ArithmeticCore.ProjectiveVanishingOrders
