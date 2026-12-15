/- Reading edition
Defines the invertible real matrix diag(1, p) for nonzero p and records that its
underlying matrix is exactly this diagonal matrix.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
noncomputable def diagOneP (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p : ℝ)] (by simp [Matrix.det_fin_two, NeZero.ne])

theorem coe_diagOneP (p : ℕ) [NeZero p] :
    ((diagOneP p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, (p : ℝ)] :=
  rfl

end ArithmeticResults
