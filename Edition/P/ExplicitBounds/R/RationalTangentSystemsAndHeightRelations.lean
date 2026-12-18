/- Reading edition
Defines polynomial systems with integral polynomials and rational parameters,
tangent vectors for the second family of equations, and bounded tangent
generators. It then states, without proof, a one-way implication giving a
small height polynomial relation among selected coordinates under many
hypotheses. Warning: `FieldInequalityAt` contains no order inequality. It
packages nonvanishing, vanishing, regularity, and tangency conditions.
`IsBounded3` is a shared name left unchanged. It bounds the parameter count
and the two polynomial families, not the parameter heights.
-/

import P.ExplicitBounds.E.EffectivePointModelRequirements
import P.ExplicitBounds.T.TangentDeterminantAndLevelBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V MvPolynomial _root_.StatementData ArithmeticCore.V.Vojta ProjectiveEstimates.LevelBounds
open Fintype (card)

structure RationalTangentSystem (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] RationalTangentSystem.fintype

namespace RationalTangentSystem
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalTangentSystem σ r)

def IsBounded3 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded2 g (𝓛.R i)) ∧ ∀ i, Bounded2 g (𝓛.ρ i)

def oneAddSumHeights : ℝ := 1 + ∑ k, ht (𝓛.c k)

def isTangentVector (x v : σ ⊕ Fin r → ℚ) : Prop :=
  ∀ i, ∑ l, evalParamsAndVars 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure FieldInequalityAt (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, evalParamsAndVars 𝓛.c x (𝓛.ρ i) = 0
  evalNeZero : aeval x (dependentJacobianDet fun i => DifferentialSpecialization.RationalExtensions.subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : IsRegularSystemAt (Finset.univ.map 𝓛.e)
      (fun i => DifferentialSpecialization.RationalExtensions.subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.isTangentVector x (V i)
  entryDelta : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  tangentRelations : ∀ k, 𝓛.isTangentVector x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalParamsAndVars 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k
        (.inl l) = 0

def MatchedGenerated {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.isTangentVector x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i =
    (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧ ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧
      Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r, (A.submatrix id B).det ≠ 0 ∧ ∀ b y,
        (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) → ∀ l,
            RationalHeights.ratPlaceAbs w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ)
                fun _ => 1

def hasBoundedTangentGenerators (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ),
    card γ' ≤ g ∧ (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧
        (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) ∧ 𝓛.MatchedGenerated x A ν Λ
end RationalTangentSystem

variable (a : ℕ) (G : ℕ → ℕ)

def tangentSystemHeightRelation : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : RationalTangentSystem σ r)
    (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (DifferentialSpecialization.RationalExtensions.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10
      * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.IsBounded3 g → 𝓛.FieldInequalityAt x V A →
      𝓛.hasBoundedTangentGenerators x A g Λ →
  (Q + 2) ^ G g * (𝓛.oneAddSumHeights + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J →
    DeterminantValuationBound x V (J / k) → hasSmallHeightRelation (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

end ArithBounds.ProjectiveEstimates.OrderedLevels
