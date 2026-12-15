/- Reading edition
Counts prime powers dividing arithmetic progression terms and bounds the product valuation
by the factorial valuation plus a logarithm when the prime does not divide the step.
-/

module
public import P.Consequences.P.ProgressionDivisibilityCountBounds

@[expose] public section

namespace ArithmeticResults

private lemma progression_term_pos {n : ℕ} (d : ℕ) (hn : 0 < n) (i : ℕ) : 0 < n + i * d := by
  omega

private lemma progression_term_le_last {n d k i : ℕ} (hi : i < k) : n + i * d ≤ progressionLastTerm n d k := by
  unfold progressionLastTerm
  have := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
  omega

private lemma progression_valuation_eq_sum_counts {n d p k b : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hb : progressionLastTerm n d k < p ^ b) :
    (progressionProduct n d k).factorization p =
      ∑ j ∈ Finset.Ico 1 b, ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card := by
  unfold progressionProduct
  rw [Nat.factorization_prod (fun i _ => (progression_term_pos d hn i).ne'), Finsupp.finsetSum_apply,
    Finset.sum_congr rfl (fun i hi => Nat.factorization_eq_card_pow_dvd_of_lt hp (progression_term_pos d hn i)
      ((progression_term_le_last (Finset.mem_range.mp hi)).trans_lt hb))]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem progression_valuation_le_factorial_log {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    (progressionProduct n d k).factorization p ≤ (Nat.factorial k).factorization p + Nat.log p (progressionLastTerm n d k) := by
  set L := Nat.log p (progressionLastTerm n d k)
  rw [progression_valuation_eq_sum_counts hn hp (Nat.lt_pow_succ_log_self hp.one_lt _),
    Nat.factorization_factorial hp (show Nat.log p k < L + 1 + Nat.log p k by omega)]
  have hCountLe : ∀ j ∈ Finset.Ico 1 (L + 1),
      ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card ≤ k / p ^ j + 1 := fun j _ =>
    progression_dvd_count_le_div_add_one n k (pow_pos hp.pos j)
      (Nat.Coprime.pow_left j (hp.coprime_iff_not_dvd.mpr hpd))
  calc _ ≤ ∑ j ∈ Finset.Ico 1 (L + 1), (k / p ^ j + 1) := Finset.sum_le_sum hCountLe
    _ = ∑ j ∈ Finset.Ico 1 (L + 1), k / p ^ j + L := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) L

theorem progression_valuation_eq_count {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hH : progressionLastTerm n d k < p ^ 2) :
    (progressionProduct n d k).factorization p = ((Finset.range k).filter (fun i => p ∣ n + i * d)).card := by
  rw [progression_valuation_eq_sum_counts hn hp hH, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    pow_one]

end ArithmeticResults
