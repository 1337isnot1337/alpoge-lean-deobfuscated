/- Reading edition
Shows that simultaneous shifted divisibility conditions for distinct prime squares
determine one residue class and bounds its population in a closed interval.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentReductions

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

private theorem modEq_prod_prime_sq_of_shift_dvd {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {n m : ℕ} (hn : ∀ i, p i ^ 2 ∣ n + a i)
    (hm : ∀ i, p i ^ 2 ∣ m + a i) : n ≡ m [MOD ∏ i, p i ^ 2] := by
  rw [Nat.modEq_iff_dvd]
  push_cast
  refine Fintype.prod_dvd_of_coprime (fun i j hij => ?_) (fun i => ?_)
  · have h := Nat.isCoprime_iff_coprime.mpr
      (Nat.Coprime.pow 2 2 ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)))
    simp only [Function.onFun]
    exact_mod_cast h
  · have h1 : ((p i ^ 2 : ℕ) : ℤ) ∣ ((m + a i : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (hm i)
    have h2 : ((p i ^ 2 : ℕ) : ℤ) ∣ ((n + a i : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (hn i)
    have h3 := dvd_sub h1 h2
    push_cast at h3
    convert h3 using 1
    ring

private theorem ncard_prime_sq_shifts_le_nat {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (x L : ℕ) :
    {n : ℕ | x ≤ n ∧ n ≤ x + L ∧ ∀ i, p i ^ 2 ∣ n + a i}.ncard ≤ L / (∏ i, p i ^ 2) + 1 := by
  set Q := ∏ i, p i ^ 2 with hQ
  calc _ ≤ ((Finset.range (L / Q + 1) : Finset ℕ) : Set ℕ).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun n => (n - x) / Q) ?_ ?_ (Finset.finite_toSet _)
        · rintro n ⟨hxn, hnBound, -⟩
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
        · rintro n ⟨hxn, -, hn⟩ m ⟨hxm, -, hm⟩ h
          have h' : n - x + x ≡ m - x + x [MOD Q] := by
            rw [Nat.sub_add_cancel hxn, Nat.sub_add_cancel hxm]
            exact modEq_prod_prime_sq_of_shift_dvd hp hinj hn hm
          have hCongr3 : (n - x) % Q = (m - x) % Q := Nat.ModEq.add_right_cancel' x h'
          have e : n - x = m - x := by
            rw [← Nat.div_add_mod (n - x) Q, ← Nat.div_add_mod (m - x) Q]
            simp only at h
            rw [h, hCongr3]
          omega
    _ = L / Q + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

theorem ncard_prime_sq_shifts_le_real : PrimeSquareCongruenceCount := by
  intro k p a x L hp hinj
  have hQ : (0 : ℝ) < ((∏ i, p i ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hp i).pos 2
  calc _ ≤ ((L / (∏ i, p i ^ 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast ncard_prime_sq_shifts_le_nat hp hinj x L
    _ = ((L / (∏ i, p i ^ 2) : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (L : ℝ) / ((∏ i, p i ^ 2 : ℕ) : ℝ) + 1 := by gcongr; exact Nat.cast_div_le
    _ ≤ _ := by gcongr; linarith

end ArithmeticCore.ExplicitTowerInstances
