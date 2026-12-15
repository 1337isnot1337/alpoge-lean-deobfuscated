/- Reading edition
Defines node polynomials, Taylor coefficient matrices, polynomial digit extraction and
stacked jet subspaces, together with the degree difference induced by pullback.
-/

module

public import P.Zeta.T.TorsionAndSuccessiveBlockVolumes
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

variable {k : ℕ} (node : Fin k → ℤ)

def nodePoly2 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (node w))

def nodePolyExcept (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (node w))

def nodeJetMatrix (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun mv row2 =>
    (Polynomial.taylor (node mv.2) (Polynomial.X ^ (row2.2 : ℕ) * nodePoly2 node ^ (row2.1 : ℕ))).coeff mv.1

def nodePolyDigit (f : ℤ[X]) (j : ℕ) : ℤ[X] := (f /ₘ nodePoly2 node ^ j) %ₘ nodePoly2 node

def interpolationDigitMatrix (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun row2 mv =>
    (nodePolyDigit node ((Polynomial.X - Polynomial.C (node mv.2)) ^ (mv.1 : ℕ) * nodePolyExcept node mv.2 ^ (2 * b))
      row2.1).coeff row2.2

variable {A : ArithmeticModel}

def stackJetSubspaces {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) : A.M.Sub (Fin (2 * b) × Fin k) :=
  SubmoduleModel.Sub.stack fun v => LocalModels.productSub (U v)

def stackedShiftedSteps (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * b) × Fin k) :=
  SubmoduleModel.Sub.stack fun v => LocalModels.productSub fun m : Fin (2 * b) => (z v).step ((b : ℝ) - m)

def pull (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : A.M.Sub (Fin (2 * b) × Fin k) :=
  SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (nodeJetMatrix node b)) V

def pullDegreeDefect (d : DegreeTheory A) (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : ℝ :=
  d.deg V - d.deg (pull node b V)

end NodeDegreeBounds

end ZetaTheory.Probabilistic
