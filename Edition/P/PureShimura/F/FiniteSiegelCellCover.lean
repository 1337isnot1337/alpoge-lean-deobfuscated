/- Reading edition
States that finitely many coordinate cells cover the domain up to the level three
congruence subgroup, that theta ratios decay exponentially on each cell, and combines both
into a further statement.
-/

import P.PureShimura.B.BoundedFamilyEquationReplacement

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H
open Matrix Complex PureShimura2.Datum2

def HasGradingProjectors {D : Datum2} (c : D.NilpotentConeData) : Prop := ∃ π : Fin 5 → SquareMatrix D.n ℚ, (∀ j, π 4 *ᵥ matrixCentralizer (c.N j) = matrixCentralizer (c.N j)) ∧ ∑ a, π a = 1 ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∀ s : ℚ, 0 < s → D.EquivariantBasisChanges D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def FiniteSiegelCellCover : Prop := ∀ D : Datum2, ∃ 𝒞 : Set D.NilpotentConeData, 𝒞.Finite ∧ (∀ c ∈ 𝒞, HasGradingProjectors c) ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ c ∈ 𝒞, act2 γ y ∈ c.set
def ThetaRatioExponentialBounds : Prop := ∀ (D : Datum2) (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.NilpotentConeData, ∃ C : ℝ, 0 < C ∧
  ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ thetaMonomialSum D θ 𝒯 y ∧ thetaMonomialSum D θ 𝒯 y ≤ C * Real.exp (-(‖y‖ / C))
def SiegelBoundsAssembly : Prop := FiniteSiegelCellCover → ThetaRatioExponentialBounds → PowerGrowthBound
def GaloisEquivThetaRatios : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (k : ℕ), (∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) → ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.EquivariantBasisChanges D α → D.EquivariantBasisChanges D β → C.GaloisCompatibleData σ x x' u → C.GaloisCompatibleData σ (modularAction D α x) x'' u'' → IsRationallyIntertwined u u'' α β →
    ∀ i j, σ (C.θ 3 (modularAction D α x) i / (D.idx5 (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (modularAction D β x') i / (D.idx5 (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
end PureShimura2.H
