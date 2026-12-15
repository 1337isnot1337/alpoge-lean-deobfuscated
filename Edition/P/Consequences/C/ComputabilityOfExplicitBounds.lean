/- Reading edition
Proves primitive recursiveness of the binary logarithm and explicit arithmetic bounds,
then derives computability of the factorial and large prime factor bounds.
-/

module
public import P.Consequences.E.EffectiveArithmeticCorollaryFramework

@[expose] public section

namespace ArithmeticResults.EffectiveArithmeticCorollaries

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem find_greatest_pow_two_eq_log (n : ℕ) :
    Nat.findGreatest (fun k => 2 ^ k ≤ n) n = Nat.log 2 n := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 ?_, fun k hk _ hUpper13 => ?_⟩
  · rintro rfl
    simp at h
  · exact hk.not_ge (Nat.le_log_of_pow_le one_lt_two hUpper13)

theorem primrec_nat_log_two : Primrec (Nat.log 2) :=
  (Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).of_eq
    find_greatest_pow_two_eq_log

theorem primrec_polynomial_error_bound : Primrec₂ polynomialErrorBound :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp Primrec.fst))

theorem primrec_factorial_index_bound :
    Primrec fun t : ℕ × ℕ × ℕ => factorialIndexBound t.1 t.2.1 t.2.2 := by
  have hd : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun t : ℕ × ℕ × ℕ => polynomialErrorBound t.2.1 t.2.2 :=
    primrec_polynomial_error_bound.comp hd (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hL
      (Primrec.nat_mul.comp (Primrec.const 3) (primrec_nat_pow.comp (Primrec.const 256) hd)))
    (primrec_nat_log_two.comp (primrec_nat_pow.comp (Primrec.nat_mul.comp
      (primrec_nat_pow.comp Primrec.fst (Primrec.const 2)) (primrec_nat_pow.comp hL (Primrec.const 9))) hd))

theorem primrec_large_prime_threshold : Primrec₂ largePrimeThreshold2 := by
  have hk : Primrec fun t : ℕ × ℕ => 6 * (t.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.const 6) (Primrec.succ.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 13)
      (Primrec.nat_mul.comp (Primrec.const 6) (primrec_nat_log_two.comp Primrec.fst)))
    (primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (primrec_nat_pow.comp hk (Primrec.succ.comp (primrec_nat_pow.comp (Primrec.const 2) hk)))) hk)

theorem computable_factorial_index_bound {K : ℕ → ℕ} (hK : Computable K) :
    Computable₂ fun e M : ℕ => factorialIndexBound (K (2 * e + 3)) (e + 2) M := by
  have he : Primrec fun t : ℕ × ℕ => 2 * t.1 + 3 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3)
  have hd : Primrec fun t : ℕ × ℕ => t.1 + 2 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have ht : Computable fun t : ℕ × ℕ => (K (2 * t.1 + 3), t.1 + 2, t.2) :=
    (hK.comp he.to_comp).pair (hd.to_comp.pair Computable.snd)
  exact (primrec_factorial_index_bound.to_comp.comp ht).of_eq fun _ => rfl

theorem computable_large_prime_threshold (K : ℕ) : Computable (largePrimeThreshold2 K) :=
  (primrec_large_prime_threshold.comp (Primrec.const K) Primrec.id).to_comp

end ArithmeticResults.EffectiveArithmeticCorollaries
