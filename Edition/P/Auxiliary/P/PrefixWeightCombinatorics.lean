/- Reading edition
Proves identities for level weights and prefix weights, including partial sums, vanishing
beyond the level, coordinatewise differences and a quadratic bound by o²·n/2 on the
min-weighted Gram sum.
-/

module

public import P.Auxiliary.T.TopWeightsAndBusemannConditions

@[expose] public section

open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleChainCancellation

variable {n : ℕ} (o : Fin n)

theorem sum_spike_mul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (levelWeight o t j : ℝ) * f j = t * f o := by
  rw [Finset.sum_eq_single o (fun j _ hj => by simp [levelWeight, hj]) (by simp)]
  simp [levelWeight]

theorem tail_sum_spike (t : ℝ≥0) (l : ℕ) : level2 (levelWeight o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [level2, Finset.sum_eq_single o (fun j _ hj => by simp [levelWeight, hj]) (by simp)]
  simp [levelWeight]

theorem prefix_weight_succ (i : ℕ) : prefixWeight o (i + 1) = prefixWeight o i + levelWeight o 1 := by
  funext j
  simp only [prefixWeight, levelWeight, Pi.add_apply]
  split_ifs <;> simp

theorem tail_sum_prefix_eq_zero_of_lt (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : level2 (prefixWeight o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [prefixWeight, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem prefix_sub_spike_eq_indicator (i : ℕ) (j : Fin n) :
    (prefixWeight o i j : ℝ) - levelWeight o i j = if (j : ℕ) < o then 1 else 0 := by
  by_cases hj : j = o
  · subst hj; simp [prefixWeight, levelWeight]
  · simp only [prefixWeight, levelWeight, hj, ite_false, Fin.lt_def]
    split_ifs <;> simp

private theorem sum_fin_lt_eq_sum_range (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (o : ℕ) then f j else 0) n, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := o.isLt
  omega

theorem prefix_sub_spike_quadratic_le (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((prefixWeight o i j : ℝ) - levelWeight o i j) * (prefixWeight o i j' - levelWeight o i j') * (min (j : ℕ) j' + 1)
      ≤ (o : ℕ) ^ 2 * n / 2 := by
  have hT : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.isLt
  calc _ ≤ ∑ j : Fin n, ∑ j' : Fin n,
        (if (j : ℕ) < o then 1 else 0) * (if (j' : ℕ) < o then (j' : ℝ) + 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
        rw [prefix_sub_spike_eq_indicator, prefix_sub_spike_eq_indicator]
        split_ifs <;> norm_num
    _ ≤ (o : ℕ) ^ 2 * n / 2 := by
        rw [← Finset.sum_mul_sum, sum_fin_lt_eq_sum_range o fun _ => 1, sum_fin_lt_eq_sum_range o fun j => (j : ℝ) + 1, hT]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        nlinarith [mul_nonneg (sq_nonneg ((o : ℕ) : ℝ)) (sub_nonneg.2 h)]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleChainCancellation
