/- Reading edition
Uses summation by parts and inverse-power estimates to prove convergence and an upper
bound of 2α/(x−1)+C for nonnegative Dirichlet series with controlled partial sums.
-/

module
public import P.Arithmetic.S.SquarefreePrimeSieveHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2

namespace DirichletBoundOfPartialSums

theorem neg_rpow_sub_succ_le {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    t ^ (-x) - (t + 1) ^ (-x) ≤ x * t ^ (-x - 1) := by
  have hOneLeT4 : 0 < t + 1 := by linarith
  have hLogBound28 : Real.log (t + 1) - Real.log t ≤ 1 / t := by
    rw [← Real.log_div hOneLeT4.ne' ht.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hOneLeT4 ht)
    have h2 : (t + 1) / t - 1 = 1 / t := by field_simp; ring
    linarith
  have hsplit : (t + 1) ^ (-x) = t ^ (-x) * Real.exp (-x * (Real.log (t + 1) - Real.log t)) := by
    rw [Real.rpow_def_of_pos hOneLeT4, Real.rpow_def_of_pos ht, ← Real.exp_add]
    congr 1; ring
  have hExp := Real.add_one_le_exp (-x * (Real.log (t + 1) - Real.log t))
  have hpos : 0 ≤ t ^ (-x) := Real.rpow_nonneg ht.le _
  have hsub : t ^ (-x - 1) = t ^ (-x) / t := Real.rpow_sub_one ht.ne' _
  rw [hsplit, hsub]
  have h3 : t ^ (-x) * (1 - x / t) ≤ t ^ (-x) * Real.exp (-x * (Real.log (t + 1) - Real.log t)) := by
    apply mul_le_mul_of_nonneg_left _ hpos
    have : -x * (1 / t) ≤ -x * (Real.log (t + 1) - Real.log t) := by
      apply mul_le_mul_of_nonpos_left hLogBound28 (by linarith)
    have h4 : 1 - x / t = -x * (1 / t) + 1 := by ring
    linarith
  have h5 : t ^ (-x) * (1 - x / t) = t ^ (-x) - x * (t ^ (-x) / t) := by ring
  linarith

theorem mul_succ_neg_rpow_le_sub {t s : ℝ} (ht : 0 < t) (hs : 1 ≤ s) :
    (s - 1) * (t + 1) ^ (-s) ≤ t ^ (1 - s) - (t + 1) ^ (1 - s) := by
  have hOneLeT4 : 0 < t + 1 := by linarith
  have hLogBound28 : 1 / (t + 1) ≤ Real.log (t + 1) - Real.log t := by
    have := Real.log_le_sub_one_of_pos (div_pos ht hOneLeT4)
    rw [Real.log_div ht.ne' hOneLeT4.ne'] at this
    have h2 : t / (t + 1) - 1 = -(1 / (t + 1)) := by field_simp; ring
    linarith
  have hsplit : t ^ (1 - s) = (t + 1) ^ (1 - s) * Real.exp ((s - 1) * (Real.log (t + 1) - Real.log t)) := by
    rw [Real.rpow_def_of_pos hOneLeT4, Real.rpow_def_of_pos ht, ← Real.exp_add]
    congr 1; ring
  have hExp := Real.add_one_le_exp ((s - 1) * (Real.log (t + 1) - Real.log t))
  have hpos : 0 ≤ (t + 1) ^ (1 - s) := Real.rpow_nonneg hOneLeT4.le _
  have hneg : (t + 1) ^ (-s) = (t + 1) ^ (1 - s) / (t + 1) := by
    rw [← Real.rpow_sub_one hOneLeT4.ne']; ring_nf
  rw [hsplit, hneg]
  have h3 : (t + 1) ^ (1 - s) * (1 + (s - 1) / (t + 1)) ≤
      (t + 1) ^ (1 - s) * Real.exp ((s - 1) * (Real.log (t + 1) - Real.log t)) := by
    apply mul_le_mul_of_nonneg_left _ hpos
    have : (s - 1) * (1 / (t + 1)) ≤ (s - 1) * (Real.log (t + 1) - Real.log t) :=
      mul_le_mul_of_nonneg_left hLogBound28 (by linarith)
    have h4 : 1 + (s - 1) / (t + 1) = (s - 1) * (1 / (t + 1)) + 1 := by ring
    linarith
  have h5 : (t + 1) ^ (1 - s) * (1 + (s - 1) / (t + 1)) =
      (t + 1) ^ (1 - s) + (s - 1) * ((t + 1) ^ (1 - s) / (t + 1)) := by ring
  linarith

theorem sum_range_neg_rpow_le {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  have key : ∀ M : ℕ, ∑ n ∈ Finset.range (M + 2), (n : ℝ) ^ (-s) ≤
      1 + (1 - ((M : ℝ) + 1) ^ (1 - s)) / (s - 1) := by
    intro M
    induction M with
    | zero =>
      simp [Finset.sum_range_succ, Real.zero_rpow (by linarith : -s ≠ 0)]
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have h := mul_succ_neg_rpow_le_sub (t := (M : ℝ) + 1) (by positivity) hs.le
      have hc : ((M + 1 + 1 : ℕ) : ℝ) = (M : ℝ) + 1 + 1 := by push_cast; ring
      rw [hc]
      have hCastEq : ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 1 + 1 := by push_cast; ring
      rw [hCastEq]
      have : ((M : ℝ) + 1 + 1) ^ (-s) ≤
          (((M : ℝ) + 1) ^ (1 - s) - ((M : ℝ) + 1 + 1) ^ (1 - s)) / (s - 1) := by
        rw [le_div_iff₀ hs1]; linarith
      have e : 1 + (1 - ((M : ℝ) + 1) ^ (1 - s)) / (s - 1) +
          (((M : ℝ) + 1) ^ (1 - s) - ((M : ℝ) + 1 + 1) ^ (1 - s)) / (s - 1) =
          1 + (1 - ((M : ℝ) + 1 + 1) ^ (1 - s)) / (s - 1) := by
        field_simp; ring
      linarith
  have hle : ∑ n ∈ Finset.range N, (n : ℝ) ^ (-s) ≤ ∑ n ∈ Finset.range (N + 2), (n : ℝ) ^ (-s) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hRpowNonneg : 0 ≤ ((N : ℝ) + 1) ^ (1 - s) := Real.rpow_nonneg (by positivity) _
  have : (1 - ((N : ℝ) + 1) ^ (1 - s)) / (s - 1) ≤ 1 / (s - 1) :=
    div_le_div_of_nonneg_right (by linarith) hs1.le
  linarith [key N]

theorem sum_range_by_parts (a f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), a n * f n =
      (∑ m ∈ Finset.range (N + 1), a m) * f N +
        ∑ n ∈ Finset.range N, (∑ m ∈ Finset.range (n + 1), a m) * (f n - f (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => _ * _) N,
      Finset.sum_range_succ (fun m => a m) (N + 1)]
    ring

theorem partial_sum_mul_rpow_diff_le {S α B θ x : ℝ} (n : ℕ) (hS : 0 ≤ S) (hSLe19 : S ≤ α * n + B * (n : ℝ) ^ (1 - θ))
    (hx : 0 < x) (hθ : 0 < θ) :
    S * ((n : ℝ) ^ (-x) - ((n + 1 : ℕ) : ℝ) ^ (-x)) ≤
      x * (α * (n : ℝ) ^ (-x) + B * (n : ℝ) ^ (-(x + θ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow,
      Real.zero_rpow (by linarith : -x ≠ 0), Real.zero_rpow (by linarith : -(x + θ) ≠ 0)]
    nlinarith
  · have ht : (0 : ℝ) < n := by exact_mod_cast hn
    have hd := neg_rpow_sub_succ_le ht        hx.le
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hc]
    have hp : 0 ≤ x * (n : ℝ) ^ (-x - 1) := mul_nonneg hx.le (Real.rpow_nonneg ht.le _)
    have h1 : S * ((n : ℝ) ^ (-x) - ((n : ℝ) + 1) ^ (-x)) ≤ S * (x * (n : ℝ) ^ (-x - 1)) :=
      mul_le_mul_of_nonneg_left hd hS
    have h2 : S * (x * (n : ℝ) ^ (-x - 1)) ≤ (α * n + B * (n : ℝ) ^ (1 - θ)) * (x * (n : ℝ) ^ (-x - 1)) :=
      mul_le_mul_of_nonneg_right hSLe19 hp
    have e1 : (n : ℝ) * (n : ℝ) ^ (-x - 1) = (n : ℝ) ^ (-x) := by
      have h := Real.rpow_add ht 1 (-x - 1)
      rw [Real.rpow_one] at h
      rw [← h]; congr 1; ring
    have e2 : (n : ℝ) ^ (1 - θ) * (n : ℝ) ^ (-x - 1) = (n : ℝ) ^ (-(x + θ)) := by
      rw [← Real.rpow_add ht]; ring_nf
    have hExpand33 : (α * n + B * (n : ℝ) ^ (1 - θ)) * (x * (n : ℝ) ^ (-x - 1)) =
        x * (α * ((n : ℝ) * (n : ℝ) ^ (-x - 1)) + B * ((n : ℝ) ^ (1 - θ) * (n : ℝ) ^ (-x - 1))) := by ring
    rw [hExpand33, e1, e2] at h2
    linarith

theorem partial_sum_mul_neg_rpow_le {S α B θ x : ℝ} (N : ℕ) (hSLe19 : S ≤ α * N + B * (N : ℝ) ^ (1 - θ))
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hx : 1 ≤ x) (hθ : 0 < θ) :
    S * (N : ℝ) ^ (-x) ≤ α + B := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith : -x ≠ 0), mul_zero]; linarith
  · have ht : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNPos : (0 : ℝ) < N := by linarith
    have hp : 0 ≤ (N : ℝ) ^ (-x) := Real.rpow_nonneg hNPos.le _
    have h2 : S * (N : ℝ) ^ (-x) ≤ (α * N + B * (N : ℝ) ^ (1 - θ)) * (N : ℝ) ^ (-x) :=
      mul_le_mul_of_nonneg_right hSLe19 hp
    have e1 : (N : ℝ) * (N : ℝ) ^ (-x) = (N : ℝ) ^ (1 - x) := by
      have h := Real.rpow_add hNPos 1 (-x)
      rw [Real.rpow_one] at h
      rw [← h, sub_eq_add_neg]
    have e2 : (N : ℝ) ^ (1 - θ) * (N : ℝ) ^ (-x) = (N : ℝ) ^ (1 - θ - x) := by
      rw [← Real.rpow_add hNPos]; ring_nf
    have h3 : (N : ℝ) ^ (1 - x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
    have h4 : (N : ℝ) ^ (1 - θ - x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
    have hExpand33 : (α * N + B * (N : ℝ) ^ (1 - θ)) * (N : ℝ) ^ (-x) =
        α * ((N : ℝ) * (N : ℝ) ^ (-x)) + B * ((N : ℝ) ^ (1 - θ) * (N : ℝ) ^ (-x)) := by ring
    rw [hExpand33, e1, e2] at h2
    nlinarith

theorem dirichlet_partial_sum_le {a : ℕ → ℝ} {α B θ x : ℝ} (ha : ∀ n, 0 ≤ a n) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hθ : 0 < θ)
    (hS : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), a m ≤ α * n + B * (n : ℝ) ^ (1 - θ))
    (hx : 1 < x) (hx2 : x ≤ 2) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), a n * (n : ℝ) ^ (-x) ≤
      2 * α / (x - 1) + (3 * α + 3 * B + 2 * B / θ) := by
  have hS0 : ∀ n : ℕ, 0 ≤ ∑ m ∈ Finset.range (n + 1), a m := fun n => Finset.sum_nonneg fun m _ => ha m
  rw [sum_range_by_parts a (fun n : ℕ => (n : ℝ) ^ (-x)) N]
  have hlast := partial_sum_mul_neg_rpow_le N (hS N) hα hB hx.le hθ
  have hSummationByParts : ∑ n ∈ Finset.range N,
      (∑ m ∈ Finset.range (n + 1), a m) * ((n : ℝ) ^ (-x) - ((n + 1 : ℕ) : ℝ) ^ (-x)) ≤
      ∑ n ∈ Finset.range N, x * (α * (n : ℝ) ^ (-x) + B * (n : ℝ) ^ (-(x + θ))) :=
    Finset.sum_le_sum fun n _ => partial_sum_mul_rpow_diff_le n (hS0 n) (hS n) (by linarith) hθ
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSummationByParts
  have hSumBoundX := sum_range_neg_rpow_le hx N
  have hSumBoundShift := sum_range_neg_rpow_le (s := x + θ) (by linarith) N
  have hInvLe : 1 / (x + θ - 1) ≤ 1 / θ := one_div_le_one_div_of_le hθ (by linarith)
  have hx1 : 0 < x - 1 := by linarith
  have hinv : 0 ≤ 1 / (x - 1) := by positivity
  have hSumNonneg : 0 ≤ ∑ n ∈ Finset.range N, (n : ℝ) ^ (-x) :=
    Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hZ2 : 0 ≤ ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(x + θ)) :=
    Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hAlphaSumLe : α * ∑ n ∈ Finset.range N, (n : ℝ) ^ (-x) ≤ α * (1 + 1 / (x - 1)) :=
    mul_le_mul_of_nonneg_left hSumBoundX hα
  have hBSumLe : B * ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(x + θ)) ≤ B * (1 + 1 / θ) :=
    mul_le_mul_of_nonneg_left (by linarith) hB
  have hScaledBound : x * (α * ∑ n ∈ Finset.range N, (n : ℝ) ^ (-x) +
      B * ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(x + θ))) ≤ 2 * (α * (1 + 1 / (x - 1)) + B * (1 + 1 / θ)) := by
    have hq : 0 ≤ α * ∑ n ∈ Finset.range N, (n : ℝ) ^ (-x) +
        B * ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(x + θ)) := by positivity
    calc _ ≤ 2 * (α * ∑ n ∈ Finset.range N, (n : ℝ) ^ (-x) +
          B * ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(x + θ))) := mul_le_mul_of_nonneg_right hx2 hq
      _ ≤ _ := by linarith
  have e : 2 * α / (x - 1) + (3 * α + 3 * B + 2 * B / θ) =
      (α + B) + 2 * (α * (1 + 1 / (x - 1)) + B * (1 + 1 / θ)) := by ring
  rw [e]
  linarith

end DirichletBoundOfPartialSums

theorem dirichlet_bound_of_partial_sums : DirichletBoundOfPartialSums := by
  intro a α β θ ha hα hθ hPartialBound hS
  refine ⟨3 * α + 3 * |β| + 2 * |β| / θ, fun x hx hx2 => ?_⟩
  have hS' : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), a m ≤ α * n + |β| * (n : ℝ) ^ (1 - θ) := by
    intro n
    have h1 : β * (n : ℝ) ^ (1 - θ) ≤ |β| * (n : ℝ) ^ (1 - θ) :=
      mul_le_mul_of_nonneg_right (le_abs_self β) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    linarith [hS n]
  have hDivEqMulRpow : ∀ n : ℕ, a n / (n : ℝ) ^ x = a n * (n : ℝ) ^ (-x) := fun n => by
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hnn : ∀ n : ℕ, 0 ≤ a n / (n : ℝ) ^ x := fun n =>
    div_nonneg (ha n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hPartialSumLe : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n / (n : ℝ) ^ x ≤
      2 * α / (x - 1) + (3 * α + 3 * |β| + 2 * |β| / θ) := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, a n / (n : ℝ) ^ x ≤ ∑ n ∈ Finset.range (N + 1), a n / (n : ℝ) ^ x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun n _ _ => hnn n)
    have h2 := DirichletBoundOfPartialSums.dirichlet_partial_sum_le ha hα (abs_nonneg β) hθ hS' hx hx2 N
    simp only [← hDivEqMulRpow] at h2
    linarith
  exact ⟨summable_of_sum_range_le hnn hPartialSumLe, Real.tsum_le_of_sum_range_le hnn hPartialSumLe⟩

end ArithmeticCore.PolynomialValues2
