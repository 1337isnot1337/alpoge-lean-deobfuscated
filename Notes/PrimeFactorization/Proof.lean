import Mathlib

/-!
Logarithmic prime factorization, after Alpöge, Anonymous and Claude.
The integer proof first sums over all natural numbers. Restricting the
index to primes then amounts to deleting zero terms.
-/

namespace PrimeFactorization

-- Project 11 · P.M39212 · lines 11–13 · adapted to a natural argument
private theorem factorizationSum (n : ℕ) :
    HasSum (fun p : ℕ => (n.factorization p : ℝ) * Real.log p) (Real.log n) := by
  rw [Real.log_nat_eq_sum_factorization]
  -- The finite sum in Mathlib runs over the support of the exponent function.
  refine hasSum_sum_of_ne_finset_zero fun p hp => ?_
  simp [Finsupp.notMem_support_iff.1 hp]

-- Project 11 · P.M39212 · lines 9–19 · adapted
-- Also project-zeros · P.M39212 · lines 9–24
theorem integerLog (q : ℤ) :
    HasSum (fun p : Nat.Primes => Real.log p * padicValInt p q) (Real.log |(q : ℝ)|) := by
  -- The same argument covers q = 0, since its factorization has empty support.
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  have allTerms := factorizationSum q.natAbs
  have primeTerms := (hasSum_subtype_iff_of_support_subset (s := {p | p.Prime}) fun p hp => by
    by_contra notPrime
    exact hp (by simp [Nat.factorization_eq_zero_of_not_prime _ notPrime])).2 allTerms
  -- On a prime, the exponent is the integer valuation of q.
  refine primeTerms.congr_fun fun p => ?_
  rw [padicValInt, ← Nat.factorization_def _ p.2, mul_comm]
  rfl

-- Project 11 · P.M02221 · lines 24–37 · adapted
theorem rationalLog {r : ℚ} (hr : r ≠ 0) :
    HasSum (fun p : Nat.Primes => (padicValRat p r : ℝ) * Real.log (p : ℕ))
      (Real.log |(r : ℝ)|) := by
  -- Subtract before reindexing anything. Both series use the same prime type.
  have difference := (integerLog r.num).sub (integerLog (r.den : ℤ))
  have logQuotient : Real.log |(r : ℝ)| =
      Real.log |(r.num : ℝ)| - Real.log |((r.den : ℤ) : ℝ)| := by
    have hn : (r.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)
    have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
    rw [Rat.cast_def, abs_div, Real.log_div (abs_ne_zero.2 hn) (abs_ne_zero.2 hd)]
    push_cast
    rfl
  rw [logQuotient]
  -- Rational valuations subtract in ℤ, so denominator primes can have negative weight.
  refine difference.congr_fun fun p => ?_
  rw [padicValRat, padicValInt.of_nat, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

-- Project 11 · P.M02221 · lines 10–22 · adapted
theorem finiteValuationSupport {r : ℚ} (hr : r ≠ 0) :
    {p : Nat.Primes | padicValRat p r ≠ 0}.Finite := by
  -- One finite set of divisors covers both the numerator and denominator.
  have productNe : r.num.natAbs * r.den ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) r.den_nz
  refine (((r.num.natAbs * r.den).divisors.finite_toSet).preimage
    Subtype.val_injective.injOn).subset fun p hp => ?_
  apply Nat.mem_divisors.mpr
  refine ⟨?_, productNe⟩
  by_contra outside
  have awayNum : ¬ ((p : ℕ) : ℤ) ∣ r.num :=
    fun h => outside (dvd_mul_of_dvd_left (Int.natCast_dvd.1 h) _)
  have awayDen : ¬ (p : ℕ) ∣ r.den := fun h => outside (dvd_mul_of_dvd_right h _)
  exact hp (by rw [padicValRat, padicValInt.eq_zero_of_not_dvd awayNum,
    padicValNat.eq_zero_of_not_dvd awayDen]; simp)

-- Project 11 · P.M02221 · lines 39–60 · adapted
theorem commonFactor {ι : Type} [Finite ι] (label : Nat.Primes → ι) {x : ι → ℚ}
    {y : ℚ} (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0) :
    ∑ᶠ p : Nat.Primes, (padicValRat p (x (label p) * y) : ℝ) * Real.log (p : ℕ) =
      (∑ᶠ p : Nat.Primes, (padicValRat p (x (label p)) : ℝ) * Real.log (p : ℕ)) +
        Real.log |(y : ℝ)| := by
  -- Each prime can choose a different x, but there are only finitely many choices.
  have varying : (Function.support fun p : Nat.Primes =>
      (padicValRat p (x (label p)) : ℝ) * Real.log (p : ℕ)).Finite :=
    (Set.finite_iUnion fun i => finiteValuationSupport (hx i)).subset fun p hp =>
      Set.mem_iUnion.2 ⟨label p, fun h => hp (by simp [h])⟩
  have fixed : (Function.support fun p : Nat.Primes =>
      (padicValRat p y : ℝ) * Real.log (p : ℕ)).Finite :=
    (finiteValuationSupport hy).subset fun p hp h => hp (by simp [h])
  -- Split at each prime before distributing the finite sum.
  have splitTerm (p : Nat.Primes) :
      (padicValRat p (x (label p) * y) : ℝ) * Real.log (p : ℕ) =
        (padicValRat p (x (label p)) : ℝ) * Real.log (p : ℕ) +
        (padicValRat p y : ℝ) * Real.log (p : ℕ) := by
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    rw [padicValRat.mul (hx _) hy, Int.cast_add, add_mul]
  have sumFixed := (rationalLog hy).tsum_eq
  rw [tsum_eq_finsum fixed] at sumFixed
  rw [finsum_congr splitTerm, finsum_add_distrib varying fixed, sumFixed]

end PrimeFactorization
