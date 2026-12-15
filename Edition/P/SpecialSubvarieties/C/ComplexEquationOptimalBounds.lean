/- Reading edition
Formulates explicit Ackermann bounds on the number and coordinate relation degrees of
optimal subvarieties defined using complex homogeneous equations in mixed and Jacobi
settings.
-/

import P.SpecialSubvarieties.E.EffectiveMixedAndJacobiZilberPink

set_option autoImplicit false
noncomputable section
namespace ZilberPink3
open Siegel2 MixedShimura2 MvPolynomial

def ComplexMixedOptimalBounds : Prop := ∀ g r M, 0 < M → level2 g ∣ M → ∀ Γ : Subgroup (SubFamily (g + r)), (∀ γ ∈ Γ, FixesLowVectors γ) →
  (∀ γ : SubFamily (g + r), FixesLowVectors γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (PreservesUpper g r M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      V = {T ∈ siegelBlockMatrices g r | ∀ P ∈ 𝒢, eval (residue_partition_sum_mem M T) P = 0} →
      {W | Optimal2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) V W}.Finite ∧
      {W | Optimal2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) V W}.ncard ≤ ack 8 (δ + M + r) ∧
      ∀ W, Optimal2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) V W →
        HasBoundedHomogeneousRelations M (dim (siegelBlockMatrices g r) (fourierJacobiSums Γ) W) (ack 8 (δ + M + r)) W
def ComplexJacobiOptimalBounds : Prop := ∀ g n M, 0 < M → level2 g ∣ M → ∀ Γ : Subgroup (SubFamily g),
  (∀ γ : SubFamily g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed2 (univ2 g n) (jacobiPolynomialFunctions Γ n) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (PreservesUpper g (n + 1) M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      (∀ p ∈ univ2 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (jacobiBlockMatrix p t)) P = 0) →
      {W | Optimal2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) V W}.Finite ∧
      {W | Optimal2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) V W}.ncard ≤ ack 8 (δ + M + 2 * n + 2) ∧
      ∀ W, Optimal2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) V W →
        JacobiRelationDegreeBound M (dim (univ2 g n) (jacobiPolynomialFunctions Γ n) W) (ack 8 (δ + M + 2 * n + 2)) W
end ZilberPink3
