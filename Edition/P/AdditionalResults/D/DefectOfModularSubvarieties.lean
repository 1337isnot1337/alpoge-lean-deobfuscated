/- Reading edition
Defines coordinate projections, admissible prime ideals avoiding the multiplicative
variables, their torus points and integer defect, and states finiteness of defect-dropping
ideals, noting that the zero ideal is admissible.
-/

import Mathlib
import P.AdditionalResults.U.UnitEquationBoundsAndPrimeDefect

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularZilberPink

noncomputable section

def leftCoords {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def rightCoords {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def torusPointsOfIdeal (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ ModularUnlikelyIntersections.complexZeroLocus q ∧ ∀ j : Fin n, rightCoords P j ≠ 0}

def sectionMassDefect (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | ModularFiniteness.HasModularRankAtMost (leftCoords '' torusPointsOfIdeal a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (TorusUnlikelyIntersections.relationRankOfSet (rightCoords '' torusPointsOfIdeal a n q) : ℤ)) - (ModularFiniteness.quotientTranscendenceDegree q : ℤ)

def FiniteCoverBelowDefect : Prop :=
  TorusUnlikelyIntersections.RelativeUnitEquationBound → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (a + n)) ℂ)),
      (∀ q ∈ Qs, Sub a n q ∧ p ≤ q ∧ sectionMassDefect a n q < e) ∧
        ∀ q, Sub a n q → p ≤ q → sectionMassDefect a n q < e → ∃ q' ∈ Qs, q' ≤ q

def OptimalSubgroupDescent : Prop :=
  TorusUnlikelyIntersections.RelativeUnitEquationBound → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    {q | Sub a n q ∧ p ≤ q ∧ ∀ q', Sub a n q' → p ≤ q' → q' < q → sectionMassDefect a n q < sectionMassDefect a n q'}.Finite

theorem zero_ideal_admissible (a n : ℕ) : Sub a n ⊥ :=
  ⟨Ideal.isPrime_bot, fun _ h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.1 h)⟩

end

end ModularZilberPink
