/- Reading edition
States in encoded form that, for a standard root datum, some threshold c0 makes every
commutative ring with invertible c! for c ≥ c0 satisfy the admissibility conditions.
-/

import P.PureShimura.T.TorusAndRootElementsOfChevalleyGroups
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}
theorem admissible_threshold_core_statement (σ : Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c₀ : ℕ) => ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → AdmissibleRing H R :=
  PureShimuraBounds2.QuantitativeReduction.bracket2 1 (exists_factorial_threshold σ) fun _ => PureShimuraBounds2.QuantitativeReduction.weightedLie_bound_of_step (exists_factorial_threshold σ) (PureShimuraBounds2.FiniteGrowthAlgebra.exists_strong_unit_bound σ)
variable {u : Fin l → Rˣ}
end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
