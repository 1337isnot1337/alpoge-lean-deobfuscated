/- Reading edition
Defines theta null vectors at r-torsion characteristics and the cone of their nonzero
scalar multiples. Also defines monomial symmetries, reduced period matrices, cusp
vanishing order and symmetric-coordinate parametrizations.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def thetaNullVector (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : LayeredIndex (Fin g) r) : ℂ := thetaChar Ω (withTensor (hpq2 b))

def thetaNullCone (g r : ℕ) : Set (LayeredIndex (Fin g) r → ℂ) := {y | ∃ (Ω : _) (c : ℂ), CellAssignment Ω ∧ c ≠ 0 ∧ y = c • thetaNullVector r Ω}

structure IsThetaMonomialAction (M : End ℂ (LayeredIndex (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (LayeredIndex (Fin g) r)) (ε : LayeredIndex (Fin g) r → ℂ), (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (hpq2 b' - hpq2 b) ∈ intLattice _ → 4 • (hpq2 (π b') - hpq2 (π b)) ∈ intLattice _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ thetaNullCone g r, M y ∈ thetaNullCone g r

def IsUniformlyPositive (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  CellAssignment Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def IsSiegelReduced (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := IsUniformlyPositive (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def HasBoundedQExpansion (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, CellAssignment Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = ex (t / r ^ 2) ^ N * φ (ex (t / r ^ 2))

abbrev SymParamSpace (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def toMatrix3 (u : SymParamSpace g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def scaledThetaVector (r : ℕ) (u : SymParamSpace g) : LayeredIndex (Fin g) r → ℂ := Complex.exp u.1 • thetaNullVector r (toMatrix3 u)

end diagonalEqualizer.K.IsFormulaDefinable

end
