/- Reading edition
Derives a truncation error of order Y^(1+ε−k) for the Möbius density series from a power
sum tail bound and squarefree modulus root estimates.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

private lemma abs_moebius_rootCount_div_pow_le (f : ℤ[X]) (k : ℕ) (C ε : ℝ)
    (h : ∀ d : ℕ, Squarefree d → (rootCountMod2 f (d ^ k) : ℝ) ≤ C * (d : ℝ) ^ ε) (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k| ≤ C * (d : ℝ) ^ (-((k : ℝ) - ε)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hs : (0 : ℝ) ≤ C := by
      have := h 1 squarefree_one
      simp at this
      linarith [(Nat.cast_nonneg (rootCountMod2 f 1) : (0 : ℝ) ≤ _)]
    simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, zero_div, abs_zero]
    exact mul_nonneg hs (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
  by_cases hsq : Squarefree d
  · have hdPos : (0 : ℝ) < d := by exact_mod_cast hd
    have hPowBound8 : (0 : ℝ) < (d : ℝ) ^ k := by positivity
    rw [abs_div, abs_mul, abs_of_pos  hPowBound8, div_le_iff₀ hPowBound8]
    have hmAux : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast this
    have hρ : |(rootCountMod2 f (d ^ k)     : ℝ)| ≤ C * (d : ℝ) ^ ε := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h d hsq
    have hsplit : C * (d : ℝ) ^ (-((k : ℝ) - ε)) * (d : ℝ) ^ k = C * (d : ℝ) ^ ε := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hdPos]
      congr 2; ring
    rw [hsplit]
    calc |(ArithmeticFunction.moebius d : ℝ)| * |(rootCountMod2 f (d ^ k) : ℝ)|
        ≤ 1 * |(rootCountMod2 f (d ^ k)     : ℝ)| := by gcongr
      _ ≤ C * (d : ℝ) ^ ε := by rw [one_mul]; exact hρ
  · have hs : (0 : ℝ) ≤ C := by
      have := h 1 squarefree_one
      simp at this
      linarith [(Nat.cast_nonneg (rootCountMod2 f 1) : (0 : ℝ) ≤ _)]
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp only [Int.cast_zero, zero_mul, zero_div, abs_zero]
    positivity

theorem density_tail_of_power_sum_tail : PowerSumTailBound → PowerFreeDensityTailBound := by
  intro hT f k C ε hk hε hLeOne h
  set a : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k with haDef
  set s : ℝ := (k : ℝ) - ε with hsDef2
  have hs1 : 1 < s := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hsDef2]; linarith
  have hC : 0 ≤ C := by
    have := h 1 squarefree_one
    simp at this
    linarith [(Nat.cast_nonneg (rootCountMod2 f 1) : (0 : ℝ) ≤ _)]
  have hbound : ∀ d, |a d| ≤ C * (d : ℝ) ^ (-s) := fun d => abs_moebius_rootCount_div_pow_le f k C ε h d
  have hg : Summable (fun d : ℕ => C * (d : ℝ) ^ (-s)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  have ha : Summable a := hg.of_norm_bounded (fun d => by rw [Real.norm_eq_abs]; exact hbound d)
  obtain ⟨MinimalLieDomainGaloisTransport, hCAux3⟩ := hT s hs1
  refine ⟨C * MinimalLieDomainGaloisTransport, fun Y hY => ?_⟩
  have ha0 : a 0 = 0 := by simp [haDef]
  have hSlice : ∑ d ∈ Finset.Icc 1 Y, a d = ∑ d ∈ Finset.range (Y + 1), a d := by
    apply Finset.sum_subset
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      simp only [Finset.mem_range]; omega
    · intro d hd hnd
      have : d = 0 := by
        simp only [Finset.mem_range] at hd
        simp only [Finset.mem_Icc, not_and_or] at hnd
        omega
      rw [this, ha0]
  have htail : powerFreeDensitySeries f k - ∑ d ∈ Finset.Icc 1 Y, a d = ∑' n, a (n + (Y + 1)) := by
    rw [hSlice, powerFreeDensitySeries, ← ha.sum_add_tsum_nat_add (Y + 1)]
    ring
  have hgs : Summable (fun n => C * ((n + (Y + 1) : ℕ) : ℝ) ^ (-s)) :=
    (summable_nat_add_iff (f := fun d : ℕ => C * (d : ℝ) ^ (-s)) (Y + 1)).mpr hg
  have hns : Summable (fun n => ‖a (n + (Y + 1))‖) :=
    hgs.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hbound _)
  have hrange : ∀ N, ∑ n ∈ Finset.range N, ‖a (n + (Y + 1))‖ ≤ C * (MinimalLieDomainGaloisTransport * (Y : ℝ) ^ (1 - s)) := by
    intro N
    calc ∑ n ∈ Finset.range N, ‖a (n + (Y + 1))‖
        ≤ ∑ n ∈ Finset.range N, C * ((n + (Y + 1) : ℕ) : ℝ) ^ (-s) :=
          Finset.sum_le_sum (fun n _ => by rw [Real.norm_eq_abs]; exact hbound _)
      _ = C * ∑ d ∈ Finset.Ioc Y (Y + N), (d : ℝ) ^ (-s) := by
          rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          have : Y + N + 1 - (Y + 1) = N := by omega
          rw [this]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [add_comm n (Y + 1)]
      _ ≤ C * (MinimalLieDomainGaloisTransport * (Y : ℝ) ^ (1 - s)) := mul_le_mul_of_nonneg_left (hCAux3 Y (Y + N) hY) hC
  have hExp : (1 : ℝ) - s = 1 + ε - k := by rw [hsDef2]; ring
  calc |powerFreeDensitySeries f k - ∑ d ∈ Finset.Icc 1 Y, a d|
      = ‖∑' n, a (n + (Y + 1))‖ := by rw [htail, Real.norm_eq_abs]
    _ ≤ ∑' n, ‖a (n + (Y + 1))‖ := norm_tsum_le_tsum_norm hns
    _ ≤ C * (MinimalLieDomainGaloisTransport * (Y : ℝ) ^ (1 - s)) := Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) hrange
    _ = C * MinimalLieDomainGaloisTransport * (Y : ℝ) ^ (1 + ε - k) := by rw [hExp]; ring

end ArithmeticCore.PolynomialValues2
