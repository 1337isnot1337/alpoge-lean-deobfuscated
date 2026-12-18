/- Reading edition
Defines approximation conditions involving independent coordinates and stabilizers of
modular approximations, together with inequalities controlling a functional under addition
and renaming.
-/

import P.Arithmetic.P.PrimewiseWittRepresentations

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.HasBoundedFibers
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}

def IsRenamingAwayFrom (I : Finset CoordSlot) (g : finiteRenamingGroup) : Prop := ∃ K : Finset CoordSlot, Disjoint I K ∧ Renaming g.1 K

def HasIndependentInvariantApprox (S : PrimePowerApproximationData d n) (I : Finset CoordSlot) (y : A.M.F) (e m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∃ (Γ : Type) (E : SampleDomain → Γ) (w : (A.res P).M.F), Indep E (PrimeCoordinates.restrictTo I) ∧
    (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def HasModApproxInvariantApprox (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → IntegerObservable) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), ModApprox ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : finiteRenamingGroup, (∀ α, rename2 h (E α) = E α) → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def GridBoundary (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset CoordSlot) (F : σ → IntegerObservable)
    (g : finiteRenamingGroup) (p m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), ModApprox ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => rename2 g⁻¹ (E α) ω) (PrimeCoordinates.restrictTo I)

structure FunctionalBounds (S : PrimePowerApproximationData d n) (I : Finset CoordSlot) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.ActiveKeysBounded y → S.ActiveKeysBounded z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : finiteRenamingGroup) (y : A.M.F), IsRenamingAwayFrom I g → S.ActiveKeysBounded y → Φ y - a' * norm2 y.centerByFirstMoment ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.ActiveKeysBounded y → Φ y ≤ a * norm2 y.centerByFirstMoment

end ArithmeticCore.E.HasBoundedFibers
