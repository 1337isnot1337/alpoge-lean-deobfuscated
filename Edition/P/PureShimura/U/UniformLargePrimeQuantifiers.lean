/- Reading edition
Introduces quantifier wrappers asserting a property holds uniformly for all sufficiently
large primes over weight data or environments, with monotonicity in the level, and states
existence of an auxiliary family.
-/

import P.PureShimura.F.FrobeniusLocalCrystalStepData
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.B.BoundedConstantGroupStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece WeightedLieData)
open Lie (isAutomorphismMatrix)
section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieData n l) (μ : Fin l → ℤ) (Λ : FiniteGrowthAlgebra.AuxVar2 l) {A R : Type} [CommRing A] [CommRing R]
variable (a : LocalAlgebraicChart n m R)
end
def forAllLargePrimesWeight (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop) : Prop :=
  FiniteGrowthAlgebra.boundedConstantStatement (degree18 := degree18) (Sₜ := Sₜ) fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c
theorem forAllLargePrimesWeight.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q} (hSource2 : forAllLargePrimesWeight (degree18 := sourceLevel) (Sₜ := sourceBounds) Q) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : forAllLargePrimesWeight (degree18 := degree18) (Sₜ := Sₜ) Q := PureShimura2.FiniteGrowthAlgebra.boundedConstantStatement.up hSource2
section
variable {p : ℕ} (e : Loc p)
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p)
variable {e}
variable (e)
def forAllLargePrimesEnv (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop) : Prop :=
  ∀ (D : Datum2) (C : D.ThetaFamilyData) (g : DominatesLogIterates D C), Top.IsVariableOrZero D → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition D).conj2 ((PureShimuraBounds2.Y.Condition C).conj2 ((PureShimuraBounds2.Y.Condition g).conj2 (Sₜ)))) degree18 PureShimuraBounds2.Y.Condition fun c => 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : Environment D C p), e.toDominatesLogIterates = g → c < p → Q e c
theorem forAllLargePrimesEnv.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q} (hSource2 : forAllLargePrimesEnv (degree18 := sourceLevel) (Sₜ := sourceBounds) Q) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : forAllLargePrimesEnv (degree18 := degree18) (Sₜ := Sₜ) Q := @fun x0 x1 hx01 hAux => (@hSource2 x0 x1 hx01 hAux).lift approachInst
def AuxiliaryFamilyExists : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 35)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e c => ∃ Y, TransitionSystem e c Y
end PureShimura2.LatticeModel
