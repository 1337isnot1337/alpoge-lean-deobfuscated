/- Reading edition
Proves `mul_log_hT_le_mul_log_x`: from
`hs : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h` and `hx : 0 < x`, the
bound `c * Real.log (h * sc.T) ≤ B * Real.log x` holds.
-/

module

public import P.Zeta.P.ProfileFamilyScaleConditions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates

theorem mul_log_hT_le_mul_log_x {ce c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hs : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h) (hx : 0 < x) :
    c * Real.log (h * sc.T) ≤ B * Real.log x := by
  have hT : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT c) hs.hPowLeH
  have hpos : 0 < (h * sc.T) ^ c := pow_pos (mul_pos hh hT) c
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.weightSum3
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have hLoLeY : sc.lo ≤ sc.Y := le_trans (sc.bounded2 P hP).1 (sc.bounded2 P hP).2
  rw [← Real.log_pow]
  exact le_trans (Real.log_le_log hpos (le_trans hs.lamLower hLoLeY)) hs.hLogBound18

end ZetaTheory.DefectVanishesOn
