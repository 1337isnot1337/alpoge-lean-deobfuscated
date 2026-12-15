/- Reading edition
Derives a conditional property from a bounded-slope input by obtaining a family of
constants and associated data, then combining them under two auxiliary hypotheses whose
predicates are defined elsewhere.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem family_reduction : ShortOffDiagonalStep := by
  intro T h1 h2 L Ω F _ _ _ _ _ _ t hB X b hg η hη
  obtain ⟨C, rfl⟩ := T.point_bound_inputs.family L Ω F t hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.point_bound_inputs.stability_of_bounds L Ω F t hB hg C b
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have hrNeZero : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : size2 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  have co := T.loc.coord L Ω F t hB C.X b S M hM.pre
  have x0 : ∀ β, M.v (S.other4 β).1 (M.par β) ≠ 0 := fun β => (map_ne_zero _).mpr fun h => by
    have := (co β).2.2.1
    simp [h] at this
  obtain ⟨μ, c0, c1, c2⟩ := NormalizedPlace.exists_ne_zero_valuation_between hB b (max_lt ((Finset.sup_lt_iff (f := fun β => M.v (S.other4 β).1
    (M.par β)) (s := S.nodeSupport2) one_pos).mpr fun β h => (negLog_pos_iff (x0 β)).mp ((co β).2.2.2 h).1)
    ((negLog_pos_iff hrNeZero).mp (r1 ▸ hη)))
  have hbMuNeZero : b.1 μ ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨S₁, M₁, U, a1, a2⟩ := h1 L Ω F t hB C.X b S M hM.pre hS μ c0 c2 fun β h => not_le.mp fun h' =>
    (((Finset.le_sup (f := fun β => M.v (S.other4 β).1 (M.par β)) h).trans (le_max_left _ _)).trans_lt c1).not_ge
      ((negLog_le_iff (x0 β) hbMuNeZero).mp h')
  obtain ⟨S₂, M₂, E, a3, hESpec⟩ := h2 L Ω F t hB C.X b S₁ M₁ a1 U μ c0 c2 a2
  exact ⟨S₂, M₂, E, μ, T.loc.fill L Ω F t hB C.X b S₂ M₂ a3, hESpec,
    r1 ▸ (negLog_le_iff hbMuNeZero hrNeZero).mpr ((le_max_right _ _).trans c1.le)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
