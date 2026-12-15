/- Reading edition
Defines propositions about finding elements of fractional ideals, balancing algebraic
integers, factoring their multiples, and bounding the resulting logarithmic costs.
-/

import P.NumberFields.F.FactorExtensionRelationDefinitionsPart2

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

def FractionalIdealApproximation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, balanceConstant F * N w ≤ w u ∧ w u ≤ 3 * balanceConstant F * N w

def BalancedMultipleExistence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ IsBalancedAt (u * v) (Real.exp (logNorm2 u))

def BalancedElementBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ balanceConstant F * c → IsBalancedAt x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * balanceConstant F * c ∧
    Real.log (balanceConstant F * c) ≤ logNorm2 x ∧ logNorm2 x ≤ Real.log (3 * balanceConstant F * c)

def BoundedFactorization2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm2 u ≤ logNorm2 U ∧
    logHouse U ≤ logHouse u + Real.log (9 * balanceConstant F) ∧ logHouse V ≤ logHouse u + Real.log (9 * balanceConstant F) ∧
    logHouse M ≤ Real.log (9 * balanceConstant F ^ 2) ∧ logNorm2 M ≤ Real.log (9 * balanceConstant F ^ 2)

def FactorizationParameterBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    parameterBound4 (rescaledRuleBound B k) F ≤ J →
    2 ≤ balanceConstant F ∧ 0 < J ∧ parameterBound4 (B (extendedDegreeBound2 k)) F ≤ 2 * J ∧
    (B (extendedDegreeBound2 k) : ℝ) * Real.log (9 * balanceConstant F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * balanceConstant F ^ 2) ≤ J ∧ Real.log (9 * balanceConstant F) ≤ J / 4

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
