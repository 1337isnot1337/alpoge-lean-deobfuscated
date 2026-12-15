/- Reading edition
Decomposes the smoothed kernel transform into deviations for individual prime shares and a
residual deviation supported on finitely many primes.
-/

module

public import P.ZeroEstimates.I.IntegratedAndSmoothedDeviationProperties

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem isShareSystem.apply_le_one2 (h : isShareSystem sh) (c : Γ) (p : ℕ) : sh c p ≤ 1 :=
  (Finset.single_le_sum (fun c' _ => h.1 c' p) (Finset.mem_univ c)).trans (h.2.1 p)

theorem log_weighted_prime_sum_congr {a b : ℕ → ℝ} (hab : ∀ p, p.Prime → a p = b p) :
    logWeightedPrimeSum a = logWeightedPrimeSum b := by
  funext X
  unfold logWeightedPrimeSum
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hab p (Finset.mem_filter.1 hp).2]

theorem smoothed_deviation_congr_on_primes {a b : ℕ → ℝ} (α : ℝ) (hab : ∀ p, p.Prime → a p = b p) :
    smoothedDeviation a α = smoothedDeviation b α := by
  unfold smoothedDeviation integratedDeviation
  rw [log_weighted_prime_sum_congr hab]

theorem smoothed_deviation_one_eq_transform : smoothedDeviation (fun _ => 1) 1 = smoothedKernelTransform := by
  unfold smoothedDeviation smoothedKernelTransform integratedDeviation logPrimeErrorPrimitive
    logWeightedPrimeSum logWeightedPrimeSum2
  simp only [one_mul]

theorem isShareSystem.residual_share_bounds (h : isShareSystem sh) (p : ℕ) :
    0 ≤ (if p.Prime then 1 - ∑ c, sh c p else 0) ∧
      (if p.Prime then 1 - ∑ c, sh c p else 0) ≤ 1 := by
  split_ifs
  · exact ⟨by linarith [h.2.1 p], by linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => h.1 c p]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem isShareSystem.residual_share_support_finite (h : isShareSystem sh) :
    (Function.support fun p : ℕ => if p.Prime then 1 - ∑ c, sh c p else 0).Finite := by
  refine h.2.2.subset fun p hp => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
  exact ⟨hp.1, fun h1 => hp.2 (by rw [h1]; ring)⟩

theorem transform_eq_share_deviations_add_residual [Nonempty Γ] (h : isShareSystem sh) {t : ℝ} (ht : 0 ≤ t) :
    smoothedKernelTransform t = ∑ c, smoothedDeviation (sh c) (1 / Fintype.card Γ) t +
      smoothedDeviation (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 t := by
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hsum := smoothedDeviation_sum (ι := Option Γ) Finset.univ
    (a := fun i => Option.elim i (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) sh)
    (α := fun i => Option.elim i 0 fun _ => 1 / (Fintype.card Γ : ℝ))
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.residual_share_bounds p).1 | exact h.1 _ p)
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.residual_share_bounds p).2 | exact h.apply_le_one2 _ p)
    (fun i => by cases i <;> simp only [Option.elim] <;> first | exact le_rfl | positivity)
    (fun i => by
      cases i <;> simp only [Option.elim]
      · exact zero_le_one
      · rw [div_le_one hn]
        exact_mod_cast Fintype.card_pos)
    ht
  simp only [Fintype.sum_option, Option.elim] at hsum
  have hα : (0 : ℝ) + ∑ _c : Γ, 1 / (Fintype.card Γ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_add, mul_one_div_cancel hn.ne']
  rw [hα, smoothed_deviation_congr_on_primes 1 (b := fun _ => 1) (fun p hp => by simp [hp]),
    smoothed_deviation_one_eq_transform] at hsum
  rw [hsum, add_comm]

end ZeroEstimates
