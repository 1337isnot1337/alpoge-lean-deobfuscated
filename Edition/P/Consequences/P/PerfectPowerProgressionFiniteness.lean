/- Reading edition
Derives finiteness of coprime arithmetic progressions whose product is a perfect power
from a binary form radical bound for lengths at least five or length four with exponent at
least three.
-/

module
public import P.Consequences.U.UniformPerfectPowerProgressionLength
public import P.Consequences.R.RadicalOfProgressionProducts

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma natural_radical_pow (y : ℕ) {l : ℕ} (hl : l ≠ 0) : abcRadical (y ^ l) = abcRadical y := by
  unfold abcRadical
  rw [Nat.primeFactors_pow y hl]

private lemma naturalRadical_le_self3 {y : ℕ} (hy : 0 < y) : abcRadical y ≤ y :=
  Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)

private lemma progression_product_le_pow (n d k : ℕ) : progressionProduct n d k ≤ (k * max n d) ^ k := by
  unfold progressionProduct
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma progression_product_pos {n : ℕ} (d k : ℕ) (hn : 0 < n) : 0 < progressionProduct n d k :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)

private lemma two_le_progression_product {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ progressionProduct n d k := by
  have hdvd : n + 1 * d ∣ progressionProduct n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd (progression_product_pos d k hn) hdvd
  omega

private lemma progression_parameters_bounded (hF : BinaryFormRadicalLowerBound) (k : ℕ) :
    ∃ B : ℕ, ∀ n d y l : ℕ, IsPerfectPowerProgression n d k y l → (5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) → n ≤ B ∧ d ≤ B := by
  obtain ⟨c, hc, hcb⟩ := radical_progression_product_lower_bound hF k k (ε := 1 / 4) (by norm_num)
  refine ⟨⌈((k : ℝ) ^ k / c) ^ 4⌉₊, fun n d y l h hkLeLam => ?_⟩
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m = max n d := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans hn ((le_max_left n d).trans_eq hm.symm)
  have hMBound2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmPos : (0 : ℝ) < m := by linarith
  have hReal : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hLowerBound : l ≠ 0 := by omega
  have hkBound5 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hLow4 := hcb (Finset.range k) subset_rfl (Finset.card_range k) n d hn hd hnd
  have hProdBound : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [hProdBound, natural_radical_pow y hLowerBound, ← Nat.cast_max, ← hm] at hLow4
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := progression_product_pos d k hn
      rw [hy, h0, zero_pow hLowerBound] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (abcRadical y : ℝ) ≤ y := by exact_mod_cast naturalRadical_le_self3 hypos
  have hPowLe32 : y ^ l ≤ (k * m) ^ k := by rw [← hy, hm]; exact progression_product_le_pow n d k
  have hPowLeReal : (y : ℝ) ^ l ≤ ((k : ℝ) * m) ^ k := by exact_mod_cast hPowLe32
  have hValLe : (y : ℝ) ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
    calc (y : ℝ) = ((y : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg y) hLowerBound).symm
      _ ≤ (((k : ℝ) * m) ^ k) ^ ((l : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hPowLeReal (by positivity)
      _ = ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  have hDivLe6 : (k : ℝ) / l ≤ k := div_le_self (Nat.cast_nonneg k) (by linarith)
  have hExp : (1 : ℝ) / 4 ≤ (k : ℝ) - 2 - 1 / 4 - k / l := by
    rcases hkLeLam with h5 | ⟨h4, h3⟩
    · have hFiveLeK : (5 : ℝ) ≤ k := by exact_mod_cast h5
      have : (k : ℝ) / l ≤ k / 2 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) hReal
      linarith
    · have hThreeLeL : (3 : ℝ) ≤ l := by exact_mod_cast h3
      have hFourStep : (k : ℝ) = 4 := by exact_mod_cast h4
      have : (k : ℝ) / l ≤ k / 3 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) hThreeLeL
      rw [hFourStep] at this ⊢
      linarith
  have hchain : c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ y := le_trans hLow4 hyR
      _ ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := hValLe
      _ = (k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hkBound5 hDivLe6) (by positivity)
      _ = (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add hmPos]
    congr 1
    ring
  have hQuarterPowLe : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le hMBound2 hExp
  have hq : c * (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4))
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQuarterPowLe hc.le) hpos.le
        _ = c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := by rw [hsplit]; ring
        _ ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have hmFour : (m : ℝ) ≤ ((k : ℝ) ^ k / c) ^ 4 := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact hq
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow hmPos.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k / c) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have hBLe3 : m ≤ ⌈((k : ℝ) ^ k / c) ^ 4⌉₊ := by
    have := le_trans hmFour (Nat.le_ceil _)
    exact_mod_cast this
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans hBLe3, ((le_max_right n d).trans_eq hm.symm).trans hBLe3⟩

theorem finite_perfect_power_progressions (hF : BinaryFormRadicalLowerBound) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsPerfectPowerProgression t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  obtain ⟨k₀, hk₀⟩ := bounded_length_of_binary_form_bound hF
  choose B hB using progression_parameters_bounded hF
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k ∈ Finset.range k₀, B k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (k₀ * D) ^ k₀ := ⟨_, rfl⟩
  refine ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
    ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
      (Set.finite_Iic (X + k₀ + D)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, hkLeLam⟩
  dsimp only at h hkLeLam
  have hk : k < k₀ := hk₀ n d k y l h
  obtain ⟨hnB, hBBound2⟩ := hB k n d y l h hkLeLam
  have hBD : B k ≤ D := hD ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := hBBound2.trans hBD
  obtain ⟨hnNonneg, hdNonneg, -, hl, hy⟩ := h
  have hLowerBound : l ≠ 0 := by omega
  have hkBound6 : 2 ≤ k := by rcases hkLeLam with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy, hX]
    calc progressionProduct n d k ≤ (k * max n d) ^ k := progression_product_le_pow n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have hFixTwoP : 2 ≤ y ^ l := hy ▸ two_le_progression_product hnNonneg hdNonneg hkBound6
  have hTwo2 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow hLowerBound] at hFixTwoP
    · exact h
  have hKey3 : y ≤ X := (Nat.le_self_pow hLowerBound y).trans hP
  have hLogX2 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left hTwo2 l).trans hP)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end ArithmeticResults
