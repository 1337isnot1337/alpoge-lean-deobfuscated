/- Reading edition
Defines locally adjusted degrees and filtration functionals, a weighted defect bound,
renaming actions, and functional inequalities for finite basic filtrations with bounded
integer steps.
-/

import P.Arithmetic.A.ArithmeticLatticeDefectsAndRelations
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.G.GridConvolutionPrimeCorrection
import P.Auxiliary.E.EventuallyValuationPairingLowerBound
import P.Auxiliary.E.EvaluationBoundsFromPrimeValuations
import P.Auxiliary.H.HasseDerivativeJetBounds
import P.PrimeCoordinates.F.FixedConeProjectionsAndRenamingAverages
import P.Auxiliary.W.WindowSplittingOfStepFiltrations

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A)

def constrainedValue (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.localHeight q T n

def localFiltrationValue (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def joinDefectAwayFrom (A : ArithmeticModel) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  Preliminaries.globalJoinDefect A U U' - Real.log q * A.localJoinDefect q U U'

def DegreeBound3 {k : ℕ} (E : IntegralSupportData A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.eval2 (0, 1)) + 186 * (E.totalRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalRadius)

abbrev actOnSub (A : ArithmeticModel) (g : finiteRenamingGroup CoordSlot) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def IsRenamingAwayFrom (I : Finset CoordSlot) (g : finiteRenamingGroup CoordSlot) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure WittWeightAtLeast (A : ArithmeticModel) (I : Finset CoordSlot) (Φ : A.M.F → ℝ) (depth5 : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y depth5 → LocalModels.IsIntegerStep z depth5 → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, IsRenamingAwayFrom I g → A.isFiniteBasic y → LocalModels.IsIntegerStep y depth5 → Φ y - a' * norm2 y.centerByFirstMoment ≤ Φ (A.toEquivariantModel.actOn g y)
  le : ∀ y, A.isFiniteBasic y → LocalModels.IsIntegerStep y depth5 → Φ y ≤ a * norm2 y.centerByFirstMoment

end ArithmeticCore.E.IsAdmissibleZeta
