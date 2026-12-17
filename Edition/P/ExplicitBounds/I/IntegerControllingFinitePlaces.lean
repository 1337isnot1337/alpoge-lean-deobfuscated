/- Reading edition
For a finitely supported weight on the finite places of a number field, each weight
either zero or at least the log of the absolute norm of the maximal ideal, and a
positive integer factor, constructs a nonzero natural number and a finite set of places.
The log of the number is at most twice the total weight. On the set, the place value is
below one and the weight is at most the factor times the negative log of the value. Off
the set, either the weight is zero or the value is the inverse absolute norm with the
weight at most the factor times its log. The sum of negative logs over the set is
bounded by the field degree times twice the total weight over the factor plus the log
absolute discriminant.
-/

import P.ExplicitBounds.F.FinitePlaceResidueCharacteristic

section

noncomputable section

namespace ArithBounds.IdealPrimes

open NumberField Module

private theorem finite_place_prod_prime_pow {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (q : ℕ) (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  simp_rw [Nat.cast_prod, map_prod, Nat.cast_pow, map_pow]
  split_ifs with h
  · refine Finset.prod_eq_single_of_mem q h fun p hp hpNeQ => ?_
    rw [hq p (hP p hp) hpNeQ, one_pow]
  · refine Finset.prod_eq_one fun p hp => ?_
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

private theorem sum_log_primes_le_log_abs_discr (F : Type) [Field F] [NumberField F] (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) :
    ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs := Finset.prod_primes_dvd _
    (fun p hp => (hP p hp).prime) fun p hp => Int.natCast_dvd.1 (hd p hp)
  have hle : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) hdvd
  rw [← Real.log_prod fun p hp => by exact_mod_cast (hP p hp).ne_zero, ← Int.cast_abs,
    ← Nat.cast_natAbs, ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun p hp => (hP p hp).pos) hle

theorem exists_integer_controlling_places (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ) (hA : 0 < A) (hfin : (Function.support n).Finite)
    (hn : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) :
    ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
      (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
      (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
        n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
      ∑ w ∈ S, -Real.log (w (u : F)) ≤
        finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|) := by
  obtain ⟨q, hq, hsum⟩ := exists_residue_prime_data F
  classical
  have hAPos : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have hMemTIff : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by simp [hT]
  have hOneLtQ : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have hLogQLeLogNorm : ∀ w : FinitePlace F,
      Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [hOneLtQ w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w =>
    (hn w).elim (fun h => h.ge) fun h => (Real.log_pos (hOneLtQ w)).le.trans ((hLogQLeLogNorm w).trans h)
  have hLogQLeN : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw =>
    (hn w).elim (fun h => absurd h ((hMemTIff w).1 hw)) fun h => (hLogQLeLogNorm w).trans h
  set Q := T.image q
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have hLogPPos : ∀ p ∈ Q, 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
  let sumOverPrime : ℕ → ℝ := fun p => ∑ w ∈ T with q w = p, n w
  have hPrimeSumNonneg : ∀ p, 0 ≤ sumOverPrime p := fun p => Finset.sum_nonneg fun w _ => hnn w
  have hNLePrimeSum : ∀ w ∈ T, n w ≤ sumOverPrime (q w) := fun w hw =>
    Finset.single_le_sum (f := n) (fun w _ => hnn w) (Finset.mem_filter.2 ⟨hw, rfl⟩)
  have hFinsumEqPrimeSum : ∑ᶠ w, n w = ∑ p ∈ Q, sumOverPrime p := by
    rw [finsum_eq_sum n hfin, ← hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem q hw) n).symm
  have hLogPLePrimeSum : ∀ p ∈ Q, Real.log p ≤ sumOverPrime p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact (hLogQLeN w hw).trans (hNLePrimeSum w hw)
  let isExceptional : ℕ → Prop := fun p => (p : ℤ) ∣ discr F ∨ A * Real.log p < sumOverPrime p
  let k : ℕ → ℕ := fun p => if isExceptional p then ⌊sumOverPrime p / (A * Real.log p)⌋₊ + 1 else 1
  have hKNeZero : ∀ p, k p ≠ 0 := fun p => by
    simp only [k]
    split_ifs <;> omega
  have hExceptionalKLogLe : ∀ p ∈ Q, isExceptional p → (k p : ℝ) * Real.log p ≤ sumOverPrime p / A + Real.log p := by
    intro p hp hc
    have hl := hLogPPos p hp
    have hx : (⌊sumOverPrime p / (A * Real.log p)⌋₊ : ℝ) ≤ sumOverPrime p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (hPrimeSumNonneg p) (mul_pos hAPos hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊sumOverPrime p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p
        ≤ (sumOverPrime p / (A * Real.log p) + 1) * Real.log p := by gcongr
      _ = sumOverPrime p / A + Real.log p := by field_simp
  have hKLogLeTwiceSum : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * sumOverPrime p := by
    intro p hp
    by_cases hc : isExceptional p
    · linarith [hExceptionalKLogLe p hp hc, div_le_self (hPrimeSumNonneg p) hA1, hLogPLePrimeSum p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [hLogPLePrimeSum p hp, hPrimeSumNonneg p]
  set exceptionalPrimes := Q.filter isExceptional
  have hExceptionalPrime : ∀ p ∈ exceptionalPrimes, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have hPlaceSpec := fun w => finite_place_prod_prime_pow (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => isExceptional (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [hFinsumEqPrimeSum, Nat.cast_prod, Finset.mul_sum,
      Real.log_prod fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact hKLogLeTwiceSum p hp
  · intro w hw
    obtain ⟨hMem34, hc⟩ := Finset.mem_filter.1 hw
    rw [hPlaceSpec w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q hMem34)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (hOneLtQ w))
    refine ⟨pow_lt_one₀ h0.le h1 (hKNeZero (q w)), ?_⟩
    have hLogQLeNegLogVal : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : sumOverPrime (q w) < A * (k (q w) * Real.log (q w)) := by
      have := Nat.lt_floor_add_one (sumOverPrime (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos hAPos (Real.log_pos (hOneLtQ w)))] at this
      simp only [k, ite_eq_left hc]
      push_cast
      linarith
    rw [Real.log_pow, neg_mul_eq_mul_neg]
    calc n w ≤ sumOverPrime (q w) := hNLePrimeSum w hMem34
      _ ≤ A * (k (q w) * Real.log (q w)) := hlt.le
      _ ≤ A * (k (q w) * -Real.log (w (q w : F))) := by gcongr
  · intro w hw
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have hMem34 : w ∈ T := (hMemTIff w).2 h0
    have hc : ¬ isExceptional (q w) := fun hc => hw (Finset.mem_filter.2 ⟨hMem34, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [isExceptional, not_or, not_lt] at hc
    rw [hPlaceSpec w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q hMem34), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (hNLePrimeSum w hMem34).trans (hc.2.trans (mul_le_mul_of_nonneg_left (hLogQLeLogNorm w) hAPos.le))⟩
  ·
    have hm0 : (∏ p ∈ exceptionalPrimes, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hExceptionalPrime p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => isExceptional (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ exceptionalPrimes, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨hMem34, hc⟩ := Finset.mem_filter.1 hw
      rw [hPlaceSpec w Q hQp k, hPlaceSpec w exceptionalPrimes hExceptionalPrime k, ite_eq_left (Finset.mem_image_of_mem q hMem34),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q hMem34, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod,
      Real.log_prod fun p hp => by exact_mod_cast pow_ne_zero _ (hExceptionalPrime p hp).ne_zero]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := sum_log_primes_le_log_abs_discr F (exceptionalPrimes.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => hExceptionalPrime p (Finset.mem_filter.1 hp).1) fun p hp => (Finset.mem_filter.1 hp).2
    have hNondivLogSumLe : ∑ p ∈ exceptionalPrimes with ¬ ((p : ℕ) : ℤ) ∣ discr F, Real.log p ≤ ∑ p ∈ Q, sumOverPrime p / A :=
      calc _ ≤ ∑ p ∈ exceptionalPrimes with ¬ ((p : ℕ) : ℤ) ∣ discr F, sumOverPrime p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            rw [le_div_iff₀ hAPos]
            linarith [((Finset.mem_filter.1 hpc).2).resolve_left hnd]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (hPrimeSumNonneg p) hAPos.le
    have hExceptionalSumLe : ∑ p ∈ exceptionalPrimes, sumOverPrime p / A ≤ ∑ p ∈ Q, sumOverPrime p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ => div_nonneg (hPrimeSumNonneg p) hAPos.le
    have hSumDivEqFinsumDiv : ∑ p ∈ Q, sumOverPrime p / A = (∑ᶠ w, n w) / A := by rw [hFinsumEqPrimeSum, Finset.sum_div]
    calc ∑ p ∈ exceptionalPrimes, (k p : ℝ) * Real.log p ≤ ∑ p ∈ exceptionalPrimes, (sumOverPrime p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp =>
            hExceptionalKLogLe p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ exceptionalPrimes, sumOverPrime p / A + (∑ p ∈ exceptionalPrimes with ((p : ℕ) : ℤ) ∣ discr F, Real.log p +
            ∑ p ∈ exceptionalPrimes with ¬ ((p : ℕ) : ℤ) ∣ discr F, Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end ArithBounds.IdealPrimes
