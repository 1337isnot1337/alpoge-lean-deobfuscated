/- Reading edition
Derives a primitive recursive bound for the initial term and common difference of a
perfect-power progression product from a separable polynomial radical estimate.
-/

module
public import P.Consequences.R.RadicalBoundForProgressionProducts

@[expose] public section

namespace ArithmeticResults

open StatementData Polynomial

def fixedLengthProgressionBound (k c : ℕ) : ℕ := (k ^ k * c) ^ 4

theorem fixed_length_bound_monotone (k : ℕ) : Monotone (fixedLengthProgressionBound k) := fun _ _ h =>
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 4

private lemma nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem fixed_length_bound_primrec : Primrec₂ fixedLengthProgressionBound :=
  nat_pow_primrec.comp (Primrec.nat_mul.comp (nat_pow_primrec.comp Primrec.fst Primrec.fst) Primrec.snd)
    (Primrec.const 4)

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

theorem progression_start_and_step_le {K : ℕ → ℕ → ℕ → ℕ} (hK : HomogeneousRadicalBound K) {n d k y l : ℕ}
    (h : IsPerfectPowerProgression n d k y l) (hkLeLam : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ fixedLengthProgressionBound k (K k (k ^ k) 3) ∧ d ≤ fixedLengthProgressionBound k (K k (k ^ k) 3) := by
  set c : ℕ := K k (k ^ k) 3 with hcEq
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
  have hLow4 := progression_product_radical_bound hK k 3 (s := Finset.range k) subset_rfl hn hnd
  rw [Finset.card_range] at hLow4
  have hProdBound : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [hProdBound, natural_radical_pow y hLowerBound, ← Nat.cast_max, ← hm, ← hcEq] at hLow4
  have hThreeLtFour : (1 : ℝ) / ((3 : ℕ) + 1) = 1 / 4 := by norm_num
  rw [hThreeLtFour] at hLow4
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := progression_product_pos d k hn
      rw [hy, h0, zero_pow hLowerBound] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (abcRadical y : ℝ) ≤ y := by exact_mod_cast naturalRadical_le_self3 hypos
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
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
  have hchain : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ c * abcRadical y := hLow4
      _ ≤ c * y := mul_le_mul_of_nonneg_left hyR hc0
      _ ≤ c * ((k : ℝ) * m) ^ ((k : ℝ) / l) := mul_le_mul_of_nonneg_left hValLe hc0
      _ = c * ((k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ c * ((k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hkBound5 hDivLe6) (by positivity)) hc0
      _ = (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]; ring
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add hmPos]
    congr 1
    ring
  have hQuarterPowLe : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le hMBound2 hExp
  have hq : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k * c := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
            mul_le_mul_of_nonneg_left hQuarterPowLe hpos.le
        _ = (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := hsplit.symm
        _ ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have hmFour : (m : ℝ) ≤ ((k : ℝ) ^ k * c) ^ 4 := by
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow hmPos.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k * c) ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
  have hBLe3 : m ≤ fixedLengthProgressionBound k c := by
    unfold fixedLengthProgressionBound
    exact_mod_cast hmFour
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans hBLe3, ((le_max_right n d).trans_eq hm.symm).trans hBLe3⟩

end ArithmeticResults
