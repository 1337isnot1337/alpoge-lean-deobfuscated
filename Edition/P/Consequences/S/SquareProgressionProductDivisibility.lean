/- Reading edition
Computes factorial and prime-power factorizations, bounds prime exponents in a square
progression product, and shows the product times d-part divides an explicit factorial
expression.
-/

module
public import P.Consequences.L.LargePrimesInPerfectPowerProgressions
public import P.Consequences.A.ArithmeticProgressionProductValuations
public import P.Consequences.S.SmallPrimeMaximalPowerProduct

@[expose] public section

namespace ArithmeticResults

private lemma factorization_factorial_of_lt_sq {p m : ℕ} (hp : p.Prime) (hm : m < p ^ 2) :
    (Nat.factorial m).factorization p = m / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rw [Nat.factorization_factorial hp (b := 2) (Nat.log_lt_of_lt_pow hm0.ne' hm)]
  simp

private lemma factorization_prod_prime_pow {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (hs q hq).ne_zero, Finset.sum_apply']
  split_ifs with hps
  · rw [Finset.sum_eq_single p (fun q hq hqp => by
        simp [Nat.factorization_pow, (hs q hq).factorization, hqp]) (by simp [hps])]
    simp [Nat.factorization_pow, (hs p hps).factorization]
  · refine Finset.sum_eq_zero fun q hq => ?_
    have hqp : q ≠ p := fun h => hps (h ▸ hq)
    simp [Nat.factorization_pow, (hs q hq).factorization, hqp]
private lemma large_prime_exponent_le {n d k y p : ℕ} (hn : 0 < n) (hp : p.Prime) (hcop : p.Coprime d)
    (hy : progressionProduct n d k = y ^ 2) (hkLeLast : k ≤ progressionLastTerm n d k) (hsq : progressionLastTerm n d k < p ^ 2) :
    (progressionProduct n d k).factorization p ≤ (Nat.factorial k).factorization p +
      ((Nat.factorial k).factorization p - 2 * (Nat.factorial (k / 2)).factorization p) := by
  have hKLtPSq : k < p ^ 2 := lt_of_le_of_lt hkLeLast hsq
  have hDivComm : k / 2 / p = k / p / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [factorization_factorial_of_lt_sq hp hKLtPSq,
    factorization_factorial_of_lt_sq hp (lt_of_le_of_lt (Nat.div_le_self _ _) hKLtPSq), hDivComm]
  have hlo := div_le_progression_dvd_count n k hp.pos hcop
  have hhi := progression_dvd_count_le_div_add_one n k hp.pos hcop
  have hcard := progression_valuation_eq_count k hn hp hsq
  have heven : (progressionProduct n d k).factorization p = 2 * y.factorization p := by
    rw [hy, Nat.factorization_pow]
    simp
  omega

private lemma small_prime_exponent_le {n d k p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hpLeSqrt : p ≤ Nat.sqrt (progressionLastTerm n d k)) :
    (progressionProduct n d k).factorization p ≤
      (Nat.factorial k).factorization p + (smallPrimePowerProduct (progressionLastTerm n d k)).factorization p := by
  have hmem : p ∈ (Finset.range (Nat.sqrt (progressionLastTerm n d k) + 1)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hpLeSqrt), hp⟩
  have hS : (smallPrimePowerProduct (progressionLastTerm n d k)).factorization p = Nat.log p (progressionLastTerm n d k) := by
    unfold smallPrimePowerProduct
    rw [factorization_prod_prime_pow (fun q hq => (Finset.mem_filter.1 hq).2)]
    simp [hmem]
  rw [hS]
  exact progression_valuation_le_factorial_log k hn hp hpd
theorem square_progression_product_dvd {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : progressionProduct n d k = y ^ 2) (hH : progressionLastTerm n d k * progressionLastTerm n d k < k ^ 3) :
    progressionProduct n d k * ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ∣
      Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) * smallPrimePowerProduct (progressionLastTerm n d k) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hH
    · exact hk
  have hkLeLast : k ≤ progressionLastTerm n d k := by
    have := Nat.le_mul_of_pos_right (k - 1) hd
    unfold progressionLastTerm
    omega
  have hBaseCase6 : IsPerfectPowerProgression n d k y 2 := ⟨hn, hd, hnd, le_rfl, hy⟩
  have hProdNeZero : progressionProduct n d k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le hn (Nat.le_add_right _ _))
  have hD0 : ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hHalfFactorialSqDvd : Nat.factorial (k / 2) ^ 2 ∣ Nat.factorial k := by
    rw [sq]
    exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))
  have hQuotNeZero : Nat.factorial k / Nat.factorial (k / 2) ^ 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hHalfFactorialSqDvd) (by positivity)).ne'
  have hS0 : smallPrimePowerProduct (progressionLastTerm n d k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hProdNeZero hD0)
    (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) hQuotNeZero) hS0)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul hProdNeZero hD0, Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) hQuotNeZero) hS0,
    Nat.factorization_mul (Nat.factorial_ne_zero _) hQuotNeZero, Nat.factorization_div hHalfFactorialSqDvd, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [factorization_prod_prime_pow (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  have hFactorLe : (if p ∈ d.primeFactors then (Nat.factorial k).factorization p else 0) ≤
      (Nat.factorial k).factorization p := by
    split_ifs <;> omega
  by_cases hA : (progressionProduct n d k).factorization p = 0
  · rw [hA]
    omega
  have hpd : ¬ p ∣ d := by
    intro hpd
    refine hA (Nat.factorization_eq_zero_of_not_dvd fun hPDvd => ?_)
    rw [progressionProduct, (Nat.Prime.prime hp).dvd_finsetProd_iff] at hPDvd
    obtain ⟨i, -, hi⟩ := hPDvd
    have hpn : p ∣ n := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd i)).1 hi
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hnd hpn hpd)
  have hpk : p < k := lt_of_not_ge fun hkp =>
    hA (Nat.factorization_eq_zero_of_not_dvd (large_prime_not_dvd_of_last_sq_lt hBaseCase6 hp hkp hH))
  have hPNotMem : p ∉ d.primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
  simp only [hPNotMem, ite_false]
  have hcop : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).2 hpd
  by_cases hsq : progressionLastTerm n d k < p ^ 2
  · have := large_prime_exponent_le hn hp hcop hy hkLeLast hsq
    omega
  · have := small_prime_exponent_le hn hp hpd (Nat.le_sqrt'.2 (not_lt.1 hsq))
    omega
end ArithmeticResults
