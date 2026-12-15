/- Reading edition
Bounds each power in a primitive equal-sum quadruple by an n-term abc estimate, using that
the radical of mᴺ is at most m, and derives a contradiction for large N.
-/

module
public import P.Arithmetic.E.EqualPowerSumsExplicitThreshold

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

namespace NTermAbcExcludesEqualPowerSums

theorem natural_radical_pow_le_base2 {m N : ℕ} (hm : 0 < m) (hN : N ≠ 0) : abcRadical (m ^ N) ≤ m := by
  unfold abcRadical
  rw [Nat.primeFactors_pow m hN]
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem power_le_from_n_term_abc {κ C N A B A' B' : ℕ} (h : NTermAbcBound 4 κ C) (hN : N ≠ 0)
    (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B')
    (hsum : A ^ N + B ^ N = A' ^ N + B' ^ N)
    (hg : Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1)
    (hWitness : NoVanishingSubsum ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N])
    (i : Fin 4) : (![A, B, A', B'] i) ^ N ≤ C * (A * B * A' * B') ^ κ := by
  have vec_zero : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 0 = (A : ℤ) ^ N := rfl
  have hSecondCoord3 : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 1 = (B : ℤ) ^ N := rfl
  have fin_two_of_pair : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 2 = -(A' : ℤ) ^ N :=
    rfl
  have vec3_eta : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 3 =
      -(B' : ℤ) ^ N := rfl
  have hz : ∑ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j = 0 := by
    rw [Fin.sum_univ_four, vec_zero, hSecondCoord3, fin_two_of_pair, vec3_eta]
    have : ((A ^ N + B ^ N : ℕ) : ℤ) = ((A' ^ N + B' ^ N : ℕ) : ℤ) := by rw [hsum]
    push_cast at this
    linarith
  have hProdAbsEq : (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs =
      (A * B * A' * B') ^ N := by
    rw [Fin.prod_univ_four, vec_zero, hSecondCoord3, fin_two_of_pair, vec3_eta]
    have : (A : ℤ) ^ N * (B : ℤ) ^ N * -(A' : ℤ) ^ N * -(B' : ℤ) ^ N =
        ((A * B * A' * B' : ℕ) : ℤ) ^ N := by
      push_cast; ring
    rw [this, Int.natAbs_pow, Int.natAbs_natCast]
  have hP : 0 < A * B * A' * B' := by positivity
  have hRadProdLe : (abcRadical (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs
      : ℝ) ≤ (A * B * A' * B' : ℕ) := by
    rw [hProdAbsEq]; exact_mod_cast natural_radical_pow_le_base2 hP hN
  have hi := h _ hz hg hWitness i
  rw [Real.rpow_natCast] at hi
  have hle : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| ≤
      (C : ℝ) * ((A * B * A' * B' : ℕ) : ℝ) ^ κ :=
    hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hRadProdLe κ)
      (Nat.cast_nonneg _))
  have hc : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| =
      ((![A, B, A', B'] i) ^ N : ℕ) := by
    fin_cases i <;> simp [abs_pow]
  rw [hc] at hle
  exact_mod_cast hle

end NTermAbcExcludesEqualPowerSums

open NTermAbcExcludesEqualPowerSums in
theorem n_term_abc_excludes_proof : NTermAbcExcludesEqualPowerSums := by
  intro κ C h N A B A' B' hA hB hA' hB' hPowBound hsum hg hWitness hProdPowLe
  have hN : N ≠ 0 := by omega
  have hb := power_le_from_n_term_abc h hN hA hB hA' hB' hsum hg hWitness
  set M := max (max A B) (max A' B') with hMDef
  have hALeM : A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBLeM : B ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAPrimeLeM : A' ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBPrimeLeM : B' ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMN : M ^ N ≤ C * (A * B * A' * B') ^ κ := by
    rcases max_choice (max A B) (max A' B') with h1 | h1 <;> rw [hMDef, h1]
    · rcases max_choice A B with h2 | h2 <;> rw [h2]
      · exact hb 0
      · exact hb 1
    · rcases max_choice A' B' with h2 | h2 <;> rw [h2]
      · exact hb 2
      · exact hb 3
  have hP : A * B * A' * B' ≤ M ^ 4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hALeM hBLeM) hAPrimeLeM) hBPrimeLeM
    simpa [pow_succ, mul_assoc] using this
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have : A = A' := by omega
    exact hPowBound this
  have hMPowLe : M ^ N ≤ C * M ^ (4 * κ) := by
    calc M ^ N ≤ C * (A * B * A' * B') ^ κ := hMN
      _ ≤ C * (M ^ 4) ^ κ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP κ)
      _ = C * M ^ (4 * κ) := by rw [← pow_mul]
  have hsplit : M ^ N = M ^ (4 * κ) * M ^ (N - 4 * κ) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < M ^ (4 * κ) := by positivity
  have hle : M ^ (N - 4 * κ) ≤ C := by
    rw [hsplit, mul_comm C] at hMPowLe
    exact Nat.le_of_mul_le_mul_left hMPowLe hpos
  have h2 : 2 ^ (C + 1) ≤ M ^ (N - 4 * κ) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hM2 _)
  have hC : C < 2 ^ (C + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num)
    (by omega))
  omega

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
