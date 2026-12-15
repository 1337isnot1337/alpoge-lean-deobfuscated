/- Reading edition
Shows that for standard root data there is an explicitly bounded constant such that every
commutative ring inverting that factorial satisfies both goodness conditions on the Lie
structure.
-/

import P.PureShimura.C.ChevalleyGroupBruhatDecomposition
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : AuxVar2 l} {Ψ : Set (Fin l → ℤ)} {g g' u : SquareMatrix n R}
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
variable (s : Function.Surjective φ)
include s
end
section
variable (γ : TaggedIndex H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
end
variable (γ : IsGoodRing H R) (δ : AdmissibleRing H R)
include γ δ
omit γ δ
theorem Std.exists_good_ring_bound (σ : Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → IsGoodRing H R ∧ AdmissibleRing H R :=
  PureShimuraBounds2.QuantitativeReduction.bracket2 1 σ.std_properties fun _ => PureShimuraBounds2.QuantitativeReduction.weightedLie_bound_of_step σ.std_properties (PureShimuraBounds2.FiniteGrowthAlgebra.exists_factorial_unit_bound σ)
end PureShimura2.FiniteGrowthAlgebra
