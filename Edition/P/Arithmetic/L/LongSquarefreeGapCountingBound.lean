/- Reading edition
Derives an upper bound proportional to N/tᵏ for the number of squarefree starting points
above a threshold followed by t nonsquarefree integers.
-/

module
public import P.Arithmetic.L.LongNonsquarefreeRunCounts
public import P.Arithmetic.D.DyadicToGlobalSquarefreeGapCounts

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open ArithmeticCore.ExplicitTowerInstances.DyadicToGlobalGapTail in
theorem long_gap_count_of_interval_bound : RunCountFromDyadic := by
  intro c hT k hk N t ht
  have hStrictAtK : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hB : 0 ≤ (gapMomentFactor k : ℝ) / (t : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) hStrictAtK.le
  have hstart : 1 ≤ gapBaseConstant c k := by simp [gapBaseConstant]
  have key := count_le_twice_of_dyadic_bound
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))
    ((gapMomentFactor k : ℝ) / (t : ℝ) ^ k) hB (gapBaseConstant c k) hstart (fun x hx => by
      calc _ ≤ (gapMomentFactor k : ℝ) * x / (t : ℝ) ^ k := hT k hk x t hx ht
        _ = (gapMomentFactor k : ℝ) / (t : ℝ) ^ k * x := by ring) N
  calc _ ≤ 2 * ((gapMomentFactor k : ℝ) / (t : ℝ) ^ k) * N := key
    _ = 2 * (gapMomentFactor k : ℝ) * N / (t : ℝ) ^ k := by ring

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
