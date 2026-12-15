/- Reading edition
Combines multiplicativity, local series evaluations and a weighted absolute moment bound
to control the difference between coefficient partial sums and the Euler product by a
multiple of Y⁻¹⁄³⁶.
-/

module

public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open Finset

private theorem sum_range_eq_sum_Icc_of_zero {g : ℕ → ℝ} (h₀ : g 0 = 0) (N : ℕ) :
    ∑ n ∈ range (N + 1), g n = ∑ n ∈ Icc 1 N, g n := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot N.succ_pos, h₀, zero_add]
  rfl

private theorem weighted_summable_and_tsum_le {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (hMomentFormula : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable (fun n : ℕ => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)) ∧
      ∑' n : ℕ, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
  have hTermNonneg3 (n : ℕ) : 0 ≤ |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) := by positivity
  have hrange (N : ℕ) : ∑ n ∈ range N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
    calc _ ≤ ∑ n ∈ range (N + 1), |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun n _ _ =>
            hTermNonneg3 n
      _ = ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_range_eq_sum_Icc_of_zero (by simp [hc₀]) N
      _ ≤ M := hMomentFormula N
  exact ⟨summable_of_sum_range_le hTermNonneg3 hrange, Real.tsum_le_of_sum_range_le hTermNonneg3 hrange⟩

private theorem abs_summable_of_weighted_bound {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (hMomentFormula : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable fun n => |c n| := by
  refine (weighted_summable_and_tsum_le hc₀ hMomentFormula).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hc₀]
  · exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.2 hn) (by norm_num))

private theorem partial_sum_error_of_weighted_bound {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (hMomentFormula : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) {Y : ℝ}
    (hY : 1 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, c n - ∑' n, c n| ≤ M * Y ^ (-(1 : ℝ) / 36) := by
  obtain ⟨hg, hMemSpan⟩ := weighted_summable_and_tsum_le hc₀ hMomentFormula
  have habs := abs_summable_of_weighted_bound hc₀ hMomentFormula
  have hWAuxiliary : 0 < Y := one_pos.trans_le hY
  set N := ⌊Y⌋₊
  set g : ℕ → ℝ := fun n => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)
  rw [← sum_range_eq_sum_Icc_of_zero hc₀, ← habs.of_abs.sum_add_tsum_nat_add (N + 1),
    sub_add_cancel_left, abs_neg]
  have htail (k : ℕ) : |c (k + (N + 1))| ≤ g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hlt : Y < ((k + (N + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.lt_floor_add_one Y, (k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hPowBound8 : Y ^ ((1 : ℝ) / 36) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 36) :=
      Real.rpow_le_rpow hWAuxiliary.le hlt.le (by norm_num)
    rw [neg_div, Real.rpow_neg hWAuxiliary.le, mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rwa [← div_eq_mul_inv, one_le_div (by positivity)]
  have hAbsTailSummable : Summable fun k => |c (k + (N + 1))| := (summable_nat_add_iff _).2 habs
  have hTailSummable : Summable fun k => g (k + (N + 1)) := (summable_nat_add_iff _).2 hg
  calc |∑' k, c (k + (N + 1))| ≤ ∑' k, |c (k + (N + 1))| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k => c (k + (N + 1))) hAbsTailSummable
      _ ≤ ∑' k, g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) :=
        Summable.tsum_le_tsum htail hAbsTailSummable (hTailSummable.mul_right _)
      _ = (∑' k, g (k + (N + 1))) * Y ^ (-(1 : ℝ) / 36) := tsum_mul_right
      _ ≤ M * Y ^ (-(1 : ℝ) / 36) := by
        gcongr
        calc ∑' k, g (k + (N + 1)) ≤ ∑' n, g n := by
              rw [← hg.sum_add_tsum_nat_add (N + 1)]
              exact le_add_of_nonneg_left (sum_nonneg fun n _ => by positivity)
          _ ≤ M := hMemSpan

theorem euler_product_error_of_moment : EulerProductFromWeightedSum := by
  intro hmul hMomentFormula hModelBound hSmallPrimes f hf
  obtain ⟨hc₀, hc₁, hMul9⟩ := hmul f hf
  have habs := abs_summable_of_weighted_bound hc₀ (hMomentFormula f hf)
  have hlocal (p : Nat.Primes) : ∑' e, weightedResidueAverage f (p ^ e) = conductorLocalFactor f p := by
    unfold conductorLocalFactor
    split_ifs with hp
    · have h23 : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by
        have h₂ := p.2.two_le
        have h₄ : (p : ℕ) ≠ 4 := fun h => absurd (h ▸ p.2) (by norm_num)
        omega
      exact (hSmallPrimes f p h23).1.tsum_eq
    · exact (hModelBound f p p.2 (not_lt.1 hp)).1.tsum_eq
  have hProdBound : HasProd (fun p : Nat.Primes => conductorLocalFactor f p) (∑' n, weightedResidueAverage f n) := by
    simpa only [hlocal] using EulerProduct.eulerProduct_hasProd hc₁
      (fun {m n} h => hMul9 m n h) (by simpa only [Real.norm_eq_abs] using habs) hc₀
  refine ⟨hProdBound.multipliable, fun Y hY => ?_⟩
  rw [hProdBound.tprod_eq]
  exact partial_sum_error_of_weighted_bound hc₀ (hMomentFormula f hf) hY

end ArithmeticResults.ConductorCount2
