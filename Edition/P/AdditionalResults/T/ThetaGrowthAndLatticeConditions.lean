/- Reading edition
Defines computable growth bounds, dimension estimates for homogeneous polynomial
evaluations, compatible symplectic transformations, lattice congruences, and torsion
conditions.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces
import P.AdditionalResults.T.ThetaFunctionsWithRealCharacteristics

namespace Model4.H

open NumberField AbelianVarietyArithmetic Hypotheses Matrix Complex
open Transcendence.K (V LayeredIndex CellAssignment thetaChar translateWitt point2 localShiftPoint sym remaining_condition)

def IsComputableIncreasingBound (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

def HasPolynomialDimensionBound {E ι : Type} [AddCommGroup E] [Module ℂ E] (U : Set E) (g : E → ι → ℂ) (C : ℕ) : Prop :=
  ∀ (k r : ℕ) (P : Fin r → MvPolynomial ι ℂ), (∀ a, (P a).IsHomogeneous k) →
    LinearIndependent ℂ (fun a (u : U) => MvPolynomial.eval (g u) (P a)) →
      r ≤ (C * (k + 1)) ^ Module.finrank ℂ E

def ext {E ι : Type} (F : E → ℂ) (g : E → ι → ℂ) (u : E) (o : Option ι) : ℂ := o.elim (F u) (g u)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure IsSymplecticLevelMap (N : ℕ) (T : V ν →ₗ[ℝ] V ν) (Ω Ω' u : Matrix ν ν ℂ) : Prop where
  ne : N ≠ 0
  sym : ∀ a b, sym (T a) (T b) = sym a b
  remaining_condition : ∀ a, remaining_condition Ω' (T a) = u *ᵥ remaining_condition Ω a
  int : ∀ l, ∃ l', (N : ℝ) • T (localShiftPoint l) = localShiftPoint l'

def One (m : ℕ) (T : V ν →ₗ[ℝ] V ν) : Prop := ∀ l, ∃ l', T (localShiftPoint l) = localShiftPoint l + (m : ℝ) • localShiftPoint l'

def IsTorsionOfOrder (m : ℕ) (a : V ν) : Prop := m ≠ 0 ∧ ∃ l, (m : ℝ) • a = localShiftPoint l

end

variable {L : ComplexSubfield} [NumberField L]
variable {r : ℕ} (ω ω' : Fin r → L)
end Model4.H
