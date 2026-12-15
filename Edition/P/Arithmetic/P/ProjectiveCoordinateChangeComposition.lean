/- Reading edition
Shows that successive coordinate changes represented by invertible matrices M and N
combine into the coordinate change represented by N times M.
-/

module
public import P.Arithmetic.C.ConjugationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

theorem coordinate_change_trans : ConjugationComposes := by
  intro F _ δ f g h M N hfg hgh x
  have hmul : ((N * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (N : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) F) := Units.val_mul N M
  rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgh, hfg]

end ArithmeticCore.UniformDegreeBound2
