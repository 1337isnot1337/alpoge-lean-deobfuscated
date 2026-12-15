/- Reading edition
Proves monotonicity of the recursive grid bound in both arguments and bounds its value at
depth l by (8M + 8) raised to 3ˡ.
-/

import P.ExplicitBounds.P.PrimeDefectBoundStatements

section

namespace ArithBounds.PrimeDefectBounds

private theorem recursiveBound_mono_parameter {l M M' : ℕ} (hM : M ≤ M') :
    ArithmeticCore.ConstantTuple2.recursiveBound l M ≤ ArithmeticCore.ConstantTuple2.recursiveBound l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem recursiveBound_mono_depth (M : ℕ) : Monotone fun l => ArithmeticCore.ConstantTuple2.recursiveBound l M :=
  monotone_nat_of_le_succ fun l =>
    (recursiveBound_mono_parameter (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem recursiveBound_mono {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    ArithmeticCore.ConstantTuple2.recursiveBound l M ≤ ArithmeticCore.ConstantTuple2.recursiveBound l' M' :=
  (recursiveBound_mono_parameter hM).trans (recursiveBound_mono_depth M' hl)

theorem recursiveBound_le_double_exponential (l M : ℕ) : ArithmeticCore.ConstantTuple2.recursiveBound l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc ArithmeticCore.ConstantTuple2.recursiveBound (l + 1) M = 2 * M + ArithmeticCore.ConstantTuple2.recursiveBound l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

end ArithBounds.PrimeDefectBounds
