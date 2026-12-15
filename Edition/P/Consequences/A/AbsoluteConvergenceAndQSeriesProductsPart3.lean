/- Reading edition
Proves absolute convergence of q-expansions valid throughout the upper half-plane and
computes product coefficients by convolution over antidiagonals.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem summable_norm_q_series_of_has_sum {n : ℕ} (hn : 0 < n) {β : ℕ → ℂ} {F : ℍ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun k => β k * qParam n τ ^ k) (F τ)) (τ : ℍ) :
    Summable fun k => ‖β k * qParam n τ ^ k‖ := by
  obtain ⟨τ', hc⟩ : ∃ τ' : ℍ, (τ' : ℂ) = (τ : ℂ) / 2 :=
    ⟨UpperHalfPlane.mk ((τ : ℂ) / 2) (by simpa using div_pos τ.im_pos two_pos), rfl⟩
  set w := qParam n (τ' : ℂ) with hwDef
  have hw : qParam n (τ : ℂ) = w ^ 2 := by
    rw [hwDef, qParam, qParam, hc, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hw1 : ‖w‖ < 1 := norm_qParam_lt_one (Nat.cast_pos.mpr hn) τ'.2
  have ht : Filter.Tendsto (fun k => ‖β k * w ^ k‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (h τ').summable.tendsto_atTop_zero
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (norm_nonneg w) hw1) ?_
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with k hk
  have hsplit : β k * (w ^ 2) ^ k = (β k * w ^ k) * w ^ k := by ring
  rw [norm_norm, hw, hsplit, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) hk.le

theorem has_sum_q_series_mul {n : ℕ} (hn : 0 < n) {β γ : ℕ → ℂ} {F G : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun k => β k * qParam n τ ^ k) (F τ))
    (hG : ∀ τ : ℍ, HasSum (fun k => γ k * qParam n τ ^ k) (G τ)) (τ : ℍ) :
    HasSum (fun k => (∑ idxPair7 ∈ Finset.HasAntidiagonal.antidiagonal k, β idxPair7.1 * γ idxPair7.2) *
      qParam n τ ^ k)
      (F τ * G τ) := by
  have hf := summable_norm_q_series_of_has_sum hn hF τ
  have hg := summable_norm_q_series_of_has_sum hn hG τ
  have hCoeffEq : (fun k => ∑ idxPair7 ∈ Finset.HasAntidiagonal.antidiagonal k,
      β idxPair7.1 * qParam n τ ^ idxPair7.1 * (γ idxPair7.2 * qParam n τ ^ idxPair7.2)) = fun k =>
      (∑ idxPair7 ∈ Finset.HasAntidiagonal.antidiagonal k, β idxPair7.1 * γ idxPair7.2) * qParam n τ ^ k := by
    funext k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idxPair7 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, pow_add]
    ring
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  rw [(hF τ).tsum_eq, (hG τ).tsum_eq] at he
  rw [hCoeffEq] at hs he
  rw [he]
  exact hs.hasSum

end ArithmeticResults
