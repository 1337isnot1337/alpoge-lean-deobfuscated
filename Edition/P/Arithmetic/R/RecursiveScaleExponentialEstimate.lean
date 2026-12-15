/- Reading edition
Uses monotonicity of the recursive height threshold and induction on the number of steps
to bound the recursive scale by a power of two.
-/

import P.Arithmetic.R.RecursiveTangentDescentHeightBounds

namespace ArithmeticCore.FixedDegree2

namespace RecursiveScaleExponentBound

theorem towerExponent_mono (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    descentBound2 d n L ≤ descentBound2 d n L' := by
  unfold descentBound2 mainScaleExponent
  gcongr

end RecursiveScaleExponentBound

theorem iterated_bound_holds : RecursiveScaleExponentBound := by
  intro d n s
  induction s with
  | zero => intro L; simp [recursiveScaleExponent]
  | succ s ih =>
    intro L
    have hL : L + descentLevelIncrement d + s * descentLevelIncrement d = L + (s + 1) * descentLevelIncrement d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (RecursiveScaleExponentBound.towerExponent_mono d n (by omega))
    · simpa [hL] using ih (L + descentLevelIncrement d)

end ArithmeticCore.FixedDegree2
