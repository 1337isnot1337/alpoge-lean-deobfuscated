/- Reading edition
Packages bounded distinct integer shifts, approximate coordinate shears, and renamed
filtrations into interpolation data, then defines generic fibers, admissible integer
pairs, and a degree budget.
-/

import P.Arithmetic.P.PrimewiseWittRepresentations
import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes
import P.Auxiliary.P.PrimeWeightedPairingLowerBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

variable {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ]

structure Datum3 (Z : σ → IntegerObservable) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  g : Fin k → finiteRenamingGroup
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, IsAdapted (renameFamily2 (g v) Z) (transvectionElem Z α γ 1 (N v)) π'
  E : ArithmeticModel.IntegralSupportData A k
  mappedLift : ∀ v, E.integralMatrices v = ClassWordReduction.negativeShearMatrix (N v)
  component2 : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  H_eq_map_weight : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace Datum3
variable {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : Datum3 Z α γ y ρ k N H π')
def eval2 (s : ℤ × ℤ) : A.M.F := F.E.eval2 (intPairToRat s)
def withinBounds (_F : Datum3 Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def UpperStack (_F : Datum3 Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end Datum3
end ArithmeticCore.E.WindowWeightTheory
