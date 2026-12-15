/- Reading edition
Uses the Möbius identity to evaluate the density series for nonzero constant polynomials
and establish the exact power-free count for separable degree-zero polynomials.
-/

module
public import P.Arithmetic.P.PolynomialValueReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2

namespace ConstantPowerFreeCountIdentity

open Polynomial ArithmeticFunction

open scoped Classical in
theorem power_free_value_count_const (c : ℤ) (k X : ℕ) : powerFreeValueCount (C c) k X = if isPowerFree k c then X else 0 := by
  unfold powerFreeValueCount
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem root_count_mod_const (c : ℤ) (n : ℕ) : rootCountMod2 (C c) n = if (n : ℤ) ∣ c then n else 0 := by
  unfold rootCountMod2
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem moebius_density_summand_const (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (moebius d : ℝ) * rootCountMod2 (C c) (d ^ k) / (d : ℝ) ^ k =
      if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0 := by
  rw [root_count_mod_const]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hdk : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  by_cases hPowDvd2 : ((d : ℕ) : ℤ) ^ k ∣ c
  · have hle : d ≤ c.natAbs := by
      have h1 : d ^ k ∣ c.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hPowDvd2
        simpa [Int.natAbs_pow] using this
      exact (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1)
    have hmem : d ∈ Finset.Icc 1 c.natAbs := Finset.mem_Icc.mpr ⟨hd, hle⟩
    have hcast : (((d ^ k : ℕ) : ℤ)) ∣ c := by exact_mod_cast hPowDvd2
    simp only [hcast, hmem, hPowDvd2, and_self, ↓reduceIte]
    push_cast
    field_simp
  · simp [hPowDvd2]

open scoped Classical in
theorem power_free_density_series_const (hM : PowerFreeMoebiusIdentity) (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    powerFreeDensitySeries (C c) k = if isPowerFree k c then 1 else 0 := by
  classical
  unfold powerFreeDensitySeries
  simp_rw [moebius_density_summand_const c hc k hk]
  rw [tsum_eq_sum (s := Finset.Icc 1 c.natAbs) (fun d hd => by simp [hd])]
  have key := hM k c c.natAbs hk hc le_rfl
  rw [Finset.sum_filter] at key
  have hsum : ∑ d ∈ Finset.Icc 1 c.natAbs,
      (if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0) =
      ((∑ d ∈ Finset.Icc 1 c.natAbs, if ((d : ℕ) : ℤ) ^ k ∣ c then moebius d else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [hd, true_and]
  rw [hsum, key]
  split_ifs <;> simp

end ConstantPowerFreeCountIdentity

open Polynomial ConstantPowerFreeCountIdentity in
theorem constant_power_free_count_identity (hM : PowerFreeMoebiusIdentity) : ConstantPowerFreeCountIdentity := by
  intro f hsep hNatDegZero k hk X
  have hf : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hNatDegZero
  set c := f.coeff 0
  have hc : c ≠ 0 := by
    intro h0
    rw [hf, h0, map_zero, Polynomial.map_zero] at hsep
    exact not_separable_zero hsep
  rw [hf, power_free_value_count_const, power_free_density_series_const hM c hc k (by omega)]
  split_ifs <;> simp

end ArithmeticCore.PolynomialValues2
