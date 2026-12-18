/- Reading edition
Extracts the standing assumptions from scale compatibility and converts between the
explicit lattice realization hypotheses and their compatibility formulation in both
directions.
-/

import P.ExplicitBounds.L.LatticeRealizationCertificates
import P.Arithmetic.L.LiftedConstraintLatticeModel

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory ArithmeticCore.E

variable {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m : ℕ}

theorem standing_assumptions_of_compatible (h : LiftedConstraints.satisfiesStageHypotheses T s m) :
    ArithBounds.LatticeRealization.StandingAssumptions T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.hOneLeMulN⟩

def toLiftedConstraintModel {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : ArithBounds.LatticeRealization.AlmostSuperadditive T s m dp w ε) : LiftedConstraints.LatticeModel2 T s m dp w ε where
  𝔏 := L.carrier
  rk := L.rankInst
  val := L.value
  Ψ := L.slope
  io := L.joinMeetDefect
  pieceDiscrepancy := L.localDist
  hNonneg18 := L.nonneg4
  rel_bound := L.localDist_le_rel
  pieceDiscrepancy_triangle := L.triangle2
  sup_bound := L.localDist_sup_left
  inf_bound := L.localDist_inf_right
  top := L.topCondition
  hPotential := L.slope_join_meet_bound
  hFlat8 := L.boundary3
  con := L.compat5
  liouville2 := L.liouville

def toAlmostSuperadditive {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : LiftedConstraints.LatticeModel2 T s m dp w ε) : ArithBounds.LatticeRealization.AlmostSuperadditive T s m dp w ε where
  carrier := L.𝔏
  rankInst := L.rk
  value := L.val
  slope := L.Ψ
  joinMeetDefect := L.io
  localDist := L.pieceDiscrepancy
  nonneg4 := L.hNonneg18
  localDist_le_rel := L.rel_bound
  triangle2 := L.pieceDiscrepancy_triangle
  localDist_sup_left := L.sup_bound
  localDist_inf_right := L.inf_bound
  topCondition := L.top
  slope_join_meet_bound := L.hPotential
  boundary3 := L.hFlat8
  compat5 := L.con
  liouville := L.liouville2

end ArithmeticCore.PrimeBounds
