/- Reading edition
Combines finite place evaluations of prime power products with a discriminant bound on
sums of prime logarithms to derive the ramified uniformizer estimate.
-/

module
public import P.Vojta.A.AuxiliaryTowerAndPlaceBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open NumberField Module

theorem finitePlace_val_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (q : ℕ)
    (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  rw [Nat.cast_prod, map_prod]
  simp_rw [Nat.cast_pow, map_pow]
  split_ifs with h
  · rw [Finset.prod_eq_single q]
    · intro p hp hNonzero
      rw [hq p (hP p hp) hNonzero, one_pow]
    · intro h'
      exact absurd h h'
  · apply Finset.prod_eq_one
    intro p hp
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

theorem sum_log_primes_le_log_discr (F : Type) [Field F] [NumberField F] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) : ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p hp).prime) (fun p hp => Int.natCast_dvd.1 (hd p hp))
  have hdNonneg : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hdNonneg) hdvd
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero), habs]
  apply Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).pos)
  have hle' : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast hle
  rwa [Nat.cast_prod] at hle'

theorem ramified_uniformizer_reduction : ramifiedUniformizerReduction := by
  intro PB F _ _ n A hA hfin hn
  obtain ⟨q, hq, hsum⟩ := PB F
  classical
  have hAPos : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have hMemT3 : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by rw [hT, Set.Finite.mem_toFinset, Function.mem_support]
  have hOneLtQ : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have hLogQLeLogNorm : ∀ w : FinitePlace F, Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [hOneLtQ w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w => by
    rcases hn w with h | h
    · exact h.ge
    · exact (Real.log_pos (hOneLtQ w)).le.trans ((hLogQLeLogNorm w).trans h)
  have hLogN2 : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw => by
    rcases hn w with h | h
    · exact absurd h ((hMemT3 w).1 hw)
    · exact (hLogQLeLogNorm w).trans h
  set Q := T.image q with hQ
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have hLogPPos : ∀ p ∈ Q, 0 < Real.log p := fun p hp => Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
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
    exact (hLogN2 w hw).trans (hNLePrimeSum w hw)
  let badPrime : ℕ → Prop := fun p : ℕ => (p : ℤ) ∣ discr F ∨ A * Real.log p < sumOverPrime p
  let k : ℕ → ℕ := fun p => if badPrime p then ⌊sumOverPrime p / (A * Real.log p)⌋₊ + 1 else 1
  have hkPos : ∀ p, 0 < k p := fun p => by
    simp only [k]
    split_ifs <;> omega
  have hExceptionalKLogLe : ∀ p ∈ Q, badPrime p → (k p : ℝ) * Real.log p ≤ sumOverPrime p / A + Real.log p := by
    intro p hp hc
    have hl := hLogPPos p hp
    have hx : (⌊sumOverPrime p / (A * Real.log p)⌋₊ : ℝ) ≤ sumOverPrime p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (hPrimeSumNonneg p) (mul_pos hAPos hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊sumOverPrime p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p ≤ (sumOverPrime p / (A * Real.log p) + 1) * Real.log p := by
          gcongr
      _ = sumOverPrime p / A + Real.log p := by rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hl.ne']
  have hKLogLeTwiceSum : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * sumOverPrime p := by
    intro p hp
    by_cases hc : badPrime p
    · have := hExceptionalKLogLe p hp hc
      have := div_le_self (hPrimeSumNonneg p) hA1
      linarith [hLogPLePrimeSum p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [hLogPLePrimeSum p hp, hPrimeSumNonneg p]
  set heightScale := Q.filter badPrime with hDenPos
  have hExceptionalPrime : ∀ p ∈ heightScale, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have hPlaceSpec := fun w => finitePlace_val_eq_one (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => badPrime (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [hFinsumEqPrimeSum, Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact hKLogLeTwiceSum p hp
  · intro w hw
    obtain ⟨hMem34, hc⟩ := Finset.mem_filter.1 hw
    rw [hPlaceSpec w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q hMem34)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (hOneLtQ w))
    refine ⟨pow_lt_one₀ h0.le h1 (hkPos (q w)).ne', ?_⟩
    rw [Real.log_pow]
    have hLogQLeNegLogVal : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : sumOverPrime (q w) < A * (k (q w) * Real.log (q w)) := by
      have hl := Real.log_pos (hOneLtQ w)
      have := Nat.lt_floor_add_one (sumOverPrime (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos hAPos hl)] at this
      simp only [k, ite_eq_left hc]
      push_cast
      calc sumOverPrime (q w) < _ := this
        _ = _ := by ring
    have h3 : (k (q w) : ℝ) * Real.log (q w) ≤ -((k (q w) : ℝ) * Real.log (w (q w : F))) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hLogQLeNegLogVal (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h3 hAPos.le
    linarith [hNLePrimeSum w hMem34]
  · intro w hw
    by_cases h0 : n w = 0
    · exact Or.inl h0
    right
    have hMem34 : w ∈ T := (hMemT3 w).2 h0
    have hc : ¬ badPrime (q w) := fun hc => hw (Finset.mem_filter.2 ⟨hMem34, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [badPrime, not_or, not_lt] at hc
    rw [hPlaceSpec w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q hMem34), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (hNLePrimeSum w hMem34).trans (hc.2.trans (mul_le_mul_of_nonneg_left (hLogQLeLogNorm w) hAPos.le))⟩
  · have hm0 : (∏ p ∈ heightScale, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hExceptionalPrime p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => badPrime (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ heightScale, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨hMem34, hc⟩ := Finset.mem_filter.1 hw
      rw [hPlaceSpec w Q hQp k, hPlaceSpec w heightScale hExceptionalPrime k, ite_eq_left (Finset.mem_image_of_mem q hMem34),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q hMem34, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (hExceptionalPrime p hp).ne_zero)]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := sum_log_primes_le_log_discr F (heightScale.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => hExceptionalPrime p (Finset.mem_filter.1 hp).1) (fun p hp => (Finset.mem_filter.1 hp).2)
    have hRest : ∑ p ∈ heightScale.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p ≤ ∑ p ∈ Q, sumOverPrime p / A := by
      calc _ ≤ ∑ p ∈ heightScale.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), sumOverPrime p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            have hlt : A * Real.log p < sumOverPrime p := ((Finset.mem_filter.1 hpc).2).resolve_left hnd
            rw [le_div_iff₀ hAPos]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (hPrimeSumNonneg p) hAPos.le
    have hExceptionalSumLe : ∑ p ∈ heightScale, sumOverPrime p / A ≤ ∑ p ∈ Q, sumOverPrime p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => div_nonneg (hPrimeSumNonneg p) hAPos.le
    have hSumDivEqFinsumDiv : ∑ p ∈ Q, sumOverPrime p / A = (∑ᶠ w, n w) / A := by rw [hFinsumEqPrimeSum, Finset.sum_div]
    calc ∑ p ∈ heightScale, (k p : ℝ) * Real.log p ≤ ∑ p ∈ heightScale, (sumOverPrime p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp => hExceptionalKLogLe p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ heightScale, sumOverPrime p / A + (∑ p ∈ heightScale.filter (fun p : ℕ => (p : ℤ) ∣ discr F), Real.log p +
            ∑ p ∈ heightScale.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end ArithmeticCore.V.AuxiliaryTower
