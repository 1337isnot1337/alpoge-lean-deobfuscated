/- Reading edition
Combines Fibonacci growth, a quotient estimate and reciprocal prime divisor sums to show
that at least one fifth of sufficiently many initial indices have qualifying primitive
primes.
-/

module
public import P.Arithmetic.F.FibonacciPrimeDensityThresholds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances Finset

namespace fibIndexDensityFromQuotient

private lemma simple_prime_part_dvd (m : ℕ) : simplePrimePart m ∣ m :=
  prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime)
    fun _ hp => Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1

private lemma one_lt_golden_ratio : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma prod_fib_div_le_golden_ratio_rpow (hFibGoldenRatioBounds : FibGoldenRatioBounds) (n : ℕ) :
    ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) ≤
      ((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
  have hφ := one_lt_golden_ratio
  set φ := (1 + Real.sqrt 5) / 2
  have hFibLe : ∀ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) ≤ φ ^ (n / l) := fun l hl => by
    have hlPos : 0 < l := Nat.pos_of_mem_primeFactors hl
    have hle : l ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hl))
      (Nat.dvd_of_mem_primeFactors hl)
    exact (hFibGoldenRatioBounds (n / l) (Nat.div_pos hle hlPos)).2
  calc ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ)
      = ∏ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) := by push_cast; rfl
    _ ≤ ∏ l ∈ n.primeFactors, φ ^ (n / l) :=
        prod_le_prod₀ (fun _ _ => by positivity) hFibLe
    _ = φ ^ (∑ l ∈ n.primeFactors, n / l) := prod_pow_eq_pow_sum _ _ _
    _ = φ ^ ((∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ φ ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hφ.le
        rw [Nat.cast_sum, mul_sum]
        refine sum_le_sum fun l _ => ?_
        rw [mul_one_div]
        exact Nat.cast_div_le

private lemma log_bound_of_no_primitive_fib_prime (hSimplePartWithoutPrimitive : FibSimplePartBoundWithoutPrimitive) (hFibGoldenRatioBounds : FibGoldenRatioBounds)
    {C : ℝ} (hOneLeC19 : 1 ≤ C) {n : ℕ} (hn : 1 ≤ n) (hno : ∀ p : ℕ, ¬ IsSimplePrimitiveFibDivisor p n)
    (hFibQuotientBound : ((Nat.fib n / simplePrimePart (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)) :
    15 / 16 * ((n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) - Real.log 3) ≤
      (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log ((1 + Real.sqrt 5) / 2) +
        Real.log C := by
  have hφ := one_lt_golden_ratio
  set φ := (1 + Real.sqrt 5) / 2
  set S := ∑ l ∈ n.primeFactors, (1 / l : ℝ)
  set F := (Nat.fib n : ℝ)
  have hFGeOne : 1 ≤ F := by
    have h : 1 ≤ Nat.fib n := Nat.fib_pos.2 hn
    show (1 : ℝ) ≤ (Nat.fib n : ℝ)
    exact_mod_cast h
  have hF0 : 0 < F := by linarith
  have hCNonneg : 0 < C := by linarith
  have hsplit : F = (simplePrimePart (Nat.fib n) : ℝ) *
      ((Nat.fib n / simplePrimePart (Nat.fib n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (simple_prime_part_dvd _)]
  have hRadLe : (simplePrimePart (Nat.fib n) : ℝ) ≤
      ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) := by
    exact_mod_cast hSimplePartWithoutPrimitive n hn hno
  have hE : (simplePrimePart (Nat.fib n) : ℝ) ≤ φ ^ ((n : ℝ) * S) :=
    hRadLe.trans (prod_fib_div_le_golden_ratio_rpow hFibGoldenRatioBounds n)
  have hFLe : F ≤ φ ^ ((n : ℝ) * S) * (C * F ^ (1 / 16 : ℝ)) := by
    rw [hsplit] at hFibQuotientBound ⊢
    exact mul_le_mul hE hFibQuotientBound (Nat.cast_nonneg _) (by positivity)
  have hLogFLe : Real.log F ≤ (n : ℝ) * S * Real.log φ + Real.log C +
      1 / 16 * Real.log F := by
    have h := Real.log_le_log hF0 hFLe
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hCNonneg.ne' (by positivity),
      Real.log_rpow (by linarith) _, Real.log_rpow hF0 _] at h
    linarith
  have hNLogPhiLe : (n : ℝ) * Real.log φ ≤ Real.log 3 + Real.log F := by
    have h := Real.log_le_log (by positivity) (hFibGoldenRatioBounds n hn).1
    rw [Real.log_pow, Real.log_mul (by norm_num) hF0.ne'] at h
    exact h
  linarith

private lemma three_halves_le_golden_ratio : (3 / 2 : ℝ) ≤ (1 + Real.sqrt 5) / 2 := by
  have : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma third_le_log_golden_ratio : (1 / 3 : ℝ) ≤ Real.log ((1 + Real.sqrt 5) / 2) := by
  have hφ := three_halves_le_golden_ratio
  have h := Real.one_sub_inv_le_log_of_pos (x := (1 + Real.sqrt 5) / 2) (by linarith)
  have hinv : ((1 + Real.sqrt 5) / 2)⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma log_bound_of_fib_index_lower_bound (C : ℕ) {n : ℕ} (hn : 48 * C + 101 ≤ n) :
    16 * (Real.log (max (C : ℝ) 1) + Real.log 3) ≤
      (n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) := by
  have hL := third_le_log_golden_ratio
  have hCNonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hLogLe : Real.log (max (C : ℝ) 1) ≤ C := by
    have := Real.log_le_sub_one_of_pos (x := max (C : ℝ) 1) (by positivity)
    have : max (C : ℝ) 1 ≤ C + 1 := max_le (by linarith) (by linarith)
    linarith
  have hLogThreeLe : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)
    linarith
  have hn' : 48 * (C : ℝ) + 101 ≤ n := by exact_mod_cast hn
  have hnCastNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end fibIndexDensityFromQuotient

open fibIndexDensityFromQuotient in
theorem fib_index_density_of_quotient_bound : fibIndexDensityFromQuotient := by
  intro C₀ hC₀ hSimplePartWithoutPrimitive hParam hFibGoldenRatioBounds N hN
  set C := max (C₀ : ℝ) 1
  have hOneLeC19 : 1 ≤ C := le_max_right _ _
  have hφ := one_lt_golden_ratio
  set φ := (1 + Real.sqrt 5) / 2
  have hL : 0 < Real.log φ := Real.log_pos hφ
  set M := 48 * C₀ + 101
  set good := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsSimplePrimitiveFibDivisor p n}
  set goodSet := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}
  set small := Set.Icc 1 M
  have hLarge : ∀ n : ℕ, M < n → (∀ p : ℕ, ¬ IsSimplePrimitiveFibDivisor p n) →
      (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ) := fun n hMlt hno => by
    have hn : 1 ≤ n := by omega
    have hb := log_bound_of_no_primitive_fib_prime hSimplePartWithoutPrimitive hFibGoldenRatioBounds hOneLeC19 hn hno
      ((hC₀ n hn).trans (by gcongr; exact le_max_left _ _))
    have hLogBound : 16 * (Real.log C + Real.log 3) ≤ n * Real.log φ := log_bound_of_fib_index_lower_bound C₀ hMlt.le
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hnCastNonneg : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra hS
    push Not at hS
    have : (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log φ <
        n * (7 / 8) * Real.log φ := by gcongr
    nlinarith
  have hcover : Set.Icc 1 N ⊆ good ∪ goodSet ∪ small := fun n hn => by
    obtain ⟨hn1, hnN⟩ := hn
    by_cases hMlt : n ≤ M
    · exact Or.inr ⟨hn1, hMlt⟩
    by_cases hg : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsSimplePrimitiveFibDivisor p n
    · exact Or.inl (Or.inl ⟨hn1, hnN, hg⟩)
    refine Or.inl (Or.inr ⟨hn1, hnN, hLarge n (by omega) fun p hp => ?_⟩)
    have h5 : 5 ≤ M := by omega
    by_cases hp2 : p = 2
    · subst hp2
      exact hp.2.2.2 3 (by norm_num) (by omega) (by decide)
    by_cases hpEqFive : p = 5
    · subst hpEqFive
      exact hp.2.2.2 5 (by norm_num) (by omega) (by decide)
    exact hg ⟨p, hp2, hpEqFive, hp⟩
  have hfin : (good ∪ goodSet ∪ small).Finite :=
    (((Set.finite_Iic N).subset fun n hn => hn.2.1).union
      ((Set.finite_Iic N).subset fun n hn => hn.2.1)).union (Set.finite_Icc 1 M)
  have hIccCard : ∀ K : ℕ, (Set.Icc 1 K).ncard = K := fun K => by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have exponentialFactor_mono : (N : ℝ) ≤ good.ncard + goodSet.ncard + M := by
    have h1 := Set.ncard_le_ncard hcover hfin
    have h2 := Set.ncard_union_le (good ∪ goodSet) small
    have h3 := Set.ncard_union_le good goodSet
    rw [hIccCard] at h1
    rw [hIccCard] at h2
    have h : N ≤ good.ncard + goodSet.ncard + M := by omega
    exact_mod_cast h
  have hCardLe : (goodSet.ncard : ℝ) ≤ 16 / 21 * N := hParam N
  have hNM : (27 * M : ℝ) ≤ N := by
    have : 27 * M ≤ N := hN
    exact_mod_cast this
  linarith

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
