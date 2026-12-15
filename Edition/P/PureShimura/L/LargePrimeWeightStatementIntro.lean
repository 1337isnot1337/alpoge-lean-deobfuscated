/- Reading edition
Turns any property holding for all primes above 3 with the normalization conditions on
adically complete rings into a leveled large-prime statement.
-/

import P.PureShimura.I.IteratedFrobeniusMatrixProducts
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LargePrimeNormalizationBound
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
variable {n l p N M : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : SquareMatrix n A} {Z : Vec2 n A} {φ : A →+* A}
theorem leveled_of_normalized_primes {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop}
    (h : ∀ p n l (H : WeightedLieData n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TaggedIndex H μ A) → Q p H μ Λ c) : forAllLargePrimesWeight (degree18 := (Nat.mul 30 (PureShimuraBounds2.Y.affineLineGrading 2))) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) Q :=
  fun n l H s => (normalized_inputs_for_large_primes s).imp_of_const fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
end PureShimura2.LatticeModel.TriBits
