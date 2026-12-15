/- Reading edition
Defines discriminant-height bounds, Lehmer-type lower bounds and generalized Fermat
exponent bounds over number fields, explicit constant combinators, and the implications
and computability claims connecting them.
-/

module
public import P.Consequences.N.NorthcottCountBound
public import P.Consequences.U.UniformFermatEquationConsequences

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Module Height

def DiscriminantHeightBound (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) →
      IntermediateField.adjoin ℚ S = ⊤ → Real.log |(discr F : ℝ)| ≤ C d * J

def LehmerTypeBound (g : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → 1 / (g d : ℝ) ≤ ht x

def GeneratedFermatBound (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C d * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def GeneralizedFermatBound (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C d * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def FermatExponentBound (N : ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, N d ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def lehmerConst (B : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1)

def summedConst (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (d + 1), (A e 0 + C e)

def fermatScale (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (5 + summedConst A C d + summedConst A C d * summedConst A C d * d)

def fermatExponentConst (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) : ℕ :=
  fermatScale A C d * g d + fermatScale A C d + 1

def LehmerBoundHolds : Prop := LehmerTypeBound (lehmerConst boundedHeightCount)

def GeneralizedFermatFromBounds : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (A d n)) →
    DiscriminantHeightBound C →
      GeneralizedFermatBound (fermatExponentConst A C (lehmerConst boundedHeightCount))

def FermatExponentFromBounds : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (A d n)) →
    DiscriminantHeightBound C →
      FermatExponentBound (fermatExponentConst A C (lehmerConst boundedHeightCount))

def ConstantsComputable : Prop :=
  Computable (lehmerConst boundedHeightCount) ∧
    ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Computable₂ A → Computable C →
      Computable (fermatExponentConst A C (lehmerConst boundedHeightCount))

def LehmerFromNorthcott : Prop :=
  ∀ B : ℕ → ℕ → ℕ, BoundedHeightCountBound B → LehmerTypeBound (lehmerConst B)

def GeneratedFermatFromInputs : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ), (∀ d, 0 < g d) → RadicalHeightSupportBound →
    DiscriminantHeightBound C → LehmerTypeBound g → (∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (A d n)) →
      GeneratedFermatBound (fermatExponentConst A C g)

def GeneralizedFromGenerated : Prop :=
  ∀ C : ℕ → ℕ, HeightInvariantUnderExtension → GeneratedFermatBound C → GeneralizedFermatBound C

def FermatFromGenerated : Prop :=
  ∀ C : ℕ → ℕ, GeneratedFermatBound C → FermatExponentBound C

end ArithmeticResults
