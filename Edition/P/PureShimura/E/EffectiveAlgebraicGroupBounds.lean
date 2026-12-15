/- Reading edition
States two effective uniformity principles, bounding the finite index of identity
components among Lie automorphism matrices, and producing unipotent-generated elements
that scale each integer eigenspace of a semisimple element by z^(c·i).
-/

import P.PureShimura.R.ReductiveStructureReductionStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix
open Lie (isAutomorphismMatrix)
def EffectiveAutomorphismFiniteIndex : Prop := ∀ n l (H : Transfer4.WeightedLieData n l), FiniteGrowthAlgebra.Std H → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (N : ℕ) => 0 < N ∧ (∀ g : SquareMatrix n ℂ, isAutomorphismMatrix H.L g → g ^ N ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ∧
  ∀ k ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ FiniteGrowthAlgebra.G H ⊤ ⊤) ∧
  ∃ cl : SquareMatrix n ℂ → Fin N, ∀ g g', isAutomorphismMatrix H.L g → isAutomorphismMatrix H.L g' → cl g = cl g' → g * g'⁻¹ ∈ FiniteGrowthAlgebra.G H ⊤ ⊤
def EffectiveTorusFromUnipotents : Prop := ∀ n (L : LieLattice2 n), (killingMatrix2 L ℚ).det ≠ 0 → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 (PureShimuraBounds2.Y.Condition L)) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : Vec2 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : Vec2 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
end PureShimura2.LatticeModel
