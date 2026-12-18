/- Reading edition
Formulates effective bounds for optimal subvarieties in mixed and Jacobi domains using
homogeneous equations, coefficient heights, number field degrees, and special hull
complexity.
-/

import P.MixedShimura.T.ThetaCoordinateSpecialSets

set_option autoImplicit false
noncomputable section
namespace ZilberPink3
open Siegel2 MixedShimura2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def residue_partition_sum_mem (M : ℕ) (T : CoordinateFamily (g + r)) : PreservesUpper g r M → ℂ :=
  let t : Fin (g + r) → ℂ := Fin.addCases (fun _ => 1) fun _ => (M : ℂ)⁻¹
  co M (Matrix.of fun i j => t i * t j * T i j)
def MixedEquationBounds (M δ D : ℕ) (H : ℝ) (V : Set (CoordinateFamily (g + r))) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (PreservesUpper g r M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    V = {T ∈ siegelBlockMatrices g r | ∀ P ∈ 𝒢, aeval (residue_partition_sum_mem M T) P = 0}
def HasBoundedHomogeneousRelations (M w : ℕ) (ω : ℝ) (W : Set (CoordinateFamily (g + r))) : Prop := ∀ c : Fin (w + 2) → PreservesUpper g r M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ T ∈ W, eval (residue_partition_sum_mem M T ∘ c) P = 0
def ComplexityAtMost2 (Γ : Subgroup (SubFamily (g + r))) (ω : ℝ) (S : Set (CoordinateFamily (g + r))) : Prop :=
  ∃ (γ : SubFamily (g + r)) (𝔥 : Lie (g + r)), FixesLowVectors γ ∧ S = hull2 (mixedOrbitRel Γ) (act2 γ.1 '' mixedLieDomain 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : MatrixFamily (g + r) ℤ, B = intToRat Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}
def OptimalSubvarietyBounds (Γ : Subgroup (SubFamily (g + r))) (M : ℕ) (ω : ℝ) (V : Set (CoordinateFamily (g + r))) : Prop :=
  {W | Optimal2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) V W}.Finite ∧
    ({W | Optimal2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) V W → HasBoundedHomogeneousRelations M (dim (siegelBlockMatrices g r) (fourierJacobiSums Γ) W) ω W ∧
      ∃ S, IsLeast {S | IsMixedSpecial Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost2 Γ ω S
def level2 (g : ℕ) : ℕ := (ack 5 (g + 66000)).factorial
def ackermannComplexityBound (g r M δ : ℕ) : ℕ := ack 5 (M + δ + 1500 * (g + r + 2) ^ 2)

def EffectiveMixedZilberPink : Prop := ∀ g r M, 0 < M → level2 g ∣ M → ∀ Γ : Subgroup (SubFamily (g + r)), (∀ γ ∈ Γ, FixesLowVectors γ) →
  (∀ γ : SubFamily (g + r), FixesLowVectors γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) V →
    (∃ 𝒢 : Set (MvPolynomial (PreservesUpper g r M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      V = {T ∈ siegelBlockMatrices g r | ∀ P ∈ 𝒢, eval (residue_partition_sum_mem M T) P = 0}) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → MixedEquationBounds M δ D H V → OptimalSubvarietyBounds Γ M ((D + H + 2) ^ ackermannComplexityBound g r M δ) V

variable {n : ℕ}
def jacobiBlockMatrix (p : SiegelFiberTorusPoint g n) (t : ℂ) : CoordinateFamily (g + (n + 1)) :=
  let z : Matrix (Fin g) (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (p.2.1 i) 0
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 z z.transpose
    (Matrix.diagonal (Fin.cons t fun j => Complex.log (p.2.2 j) / (Real.pi * Complex.I))))
def JacobiEquationBounds (M δ D : ℕ) (H : ℝ) (V : Set (SiegelFiberTorusPoint g n)) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (PreservesUpper g (n + 1) M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    ∀ p ∈ univ2 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, aeval (co M (jacobiBlockMatrix p t)) P = 0
def JacobiRelationDegreeBound (M w : ℕ) (ω : ℝ) (W : Set (SiegelFiberTorusPoint g n)) : Prop := ∀ c : Fin (w + 3) → PreservesUpper g (n + 1) M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 3)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧
    ∀ p ∈ W, ∀ t, eval (co M (jacobiBlockMatrix p t) ∘ c) P = 0
def JacobiSpecialComplexityBound (Γ : Subgroup (SubFamily g)) (M : ℕ) (ω : ℝ) (S : Set (SiegelFiberTorusPoint g n)) : Prop :=
  ∃ (𝔥 : Lie (g + (n + 1))) (N : ℕ), (N : ℝ) ≤ ω ∧ SizeAtMost2 𝔥 N ∧
    S = hull2 (jacobiOrbitRel Γ) {p ∈ univ2 g n | ∃ T ∈ mixedLieDomain 𝔥, NonzeroScalarProportional (co M T) (co M (jacobiBlockMatrix p 0))}
def FewJacobiOptimal (Γ : Subgroup (SubFamily g)) (M : ℕ) (ω : ℝ) (V : Set (SiegelFiberTorusPoint g n)) : Prop :=
  {W | Optimal2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) V W}.Finite ∧
    ({W | Optimal2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) V W → JacobiRelationDegreeBound M (dim (univ2 g n) (jacobiPolynomialFunctions Γ n) W) ω W ∧
      ∃ S, IsLeast {S | IsJacobiSpecial Γ S ∧ W ⊆ S} S ∧ JacobiSpecialComplexityBound Γ M ω S

def EffectiveJacobiZilberPink : Prop := ∀ g n M, 0 < M → level2 g ∣ M → ∀ Γ : Subgroup (SubFamily g),
  (∀ γ : SubFamily g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed2 (univ2 g n) (jacobiPolynomialFunctions Γ n) V →
    (∃ 𝒢 : Set (MvPolynomial (PreservesUpper g (n + 1) M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ univ2 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (jacobiBlockMatrix p t)) P = 0) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → JacobiEquationBounds M δ D H V → FewJacobiOptimal Γ M ((D + H + 2) ^ ackermannComplexityBound g (n + 1) M (δ + n + 1)) V
end ZilberPink3
