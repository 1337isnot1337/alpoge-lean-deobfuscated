/- Reading edition
Defines constrained degrees, local filtration values, join defects excluding one prime, a
global evaluation defect budget, and the renaming action on subobjects.
-/

import P.Arithmetic.A.ArithmeticLatticeEstimateStatements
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

def totalLocalDefectBound {k : ℕ} (E : IntegralSupportData A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.eval2 (0, 1)) + 186 * (E.totalRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalRadius)

abbrev actOnSub (A : ArithmeticModel) (g : finiteRenamingGroup CoordSlot) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

end ArithmeticCore.E.IsAdmissibleZeta
