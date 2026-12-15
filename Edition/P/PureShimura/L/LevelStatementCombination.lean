/- Reading edition
Combines two leveled large-prime statements, together with an implication between them,
into a single leveled statement at a suitable combined level and stage.
-/

import P.PureShimura.F.FunctorialityOfFrobeniusStructures
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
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
variable {n l p m : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : LocalAlgebraicChart n m R} {x x' : R →+* A} {Y G G' : SquareMatrix n A} {φ : A →+* A} {ψ : B →+* B}
theorem leveled_statement_combine {level12 levelTwo : ℕ} {testBounds bounds7 : PureShimuraBounds2.Y.KernelTestBounds} {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → Prop} (h : forAllLargePrimesWeight (degree18 := level12) (Sₜ := testBounds) fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : forAllLargePrimesWeight (degree18 := levelTwo) (Sₜ := bounds7) fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : forAllLargePrimesWeight (degree18 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) level12) levelTwo))) (Sₜ := (testBounds).conj2 (bounds7)) fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let (.intro (b := _) c ⟨c0, a⟩) := h n l H s
  let (.intro (b := _) c' ⟨_, b⟩) := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
end PureShimura2.LatticeModel.TriBits
