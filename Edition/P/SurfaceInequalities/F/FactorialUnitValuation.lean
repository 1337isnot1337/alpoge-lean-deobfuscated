/- Reading edition
Proves natural numbers have valuation at most one under any valuation and that a unit
factorial N! forces every 1 ≤ j ≤ N to be a unit, assembling a lift statement.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.FactorialUnitValuation

open Module

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem valuation_nat_cast_le_one16 (w : Valuation K Γ) (n : ℕ) : w (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih w.map_one.le)

theorem valuation_nat_cast_eq_one_of_factorial (w : Valuation K Γ) {N j : ℕ} (h : w (N.factorial : K) = 1) (hj0 : 0 < j)
    (hj : j ≤ N) : w (j : K) = 1 := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hj0 hj
  rw [hm, Nat.cast_mul, map_mul] at h
  refine le_antisymm (valuation_nat_cast_le_one16 w j) ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  have : w (j : K) * w (m : K) < 1 :=
    calc w (j : K) * w (m : K) ≤ w (j : K) * 1 := by gcongr; exact valuation_nat_cast_le_one16 w m
      _ = w (j : K) := mul_one _
      _ < 1 := hlt
  exact this.ne h

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.FactorialUnitValuation

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module FactorialUnitValuation

theorem factorial_unit_lift_holds : TracePowerBoundStep := by
  intro hN k K Γ _ _ _ _ _ _ w φ γ N hn hfac hBound
  obtain ⟨e, he0, hrec, hrel⟩ := hN k K φ
  set n := finrank k K
  have hMappedCoeffBound : ∀ j ≤ n, w (algebraMap k K (e j)) ≤ γ ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [he0]
      have h1 := congrArg (fun a => w (algebraMap k K a)) (hrec j)
      simp only [map_mul, map_natCast, valuation_nat_cast_eq_one_of_factorial w hfac hj0 (hj.trans hn), one_mul] at h1
      rw [h1, map_neg, Valuation.map_neg]
      rw [map_sum]
      refine Valuation.map_sum_le w fun i hi => ?_
      have hi' : i < j := Finset.mem_range.mp hi
      rw [map_mul, map_mul]
      have hji : j - i = (j - i - 1) + 1 := by omega
      have ht := hBound (j - i - 1) (by omega)
      rw [← hji] at ht
      calc w (algebraMap k K (e i)) * w (algebraMap k K (Algebra.trace k K (φ ^ (j - i))))
          ≤ γ ^ i * γ ^ (j - i) := mul_le_mul' (ih i hi' (by omega)) ht
        _ = γ ^ j := by rw [← pow_add]; congr 1; omega
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hpos : (0 : Γ) < w φ := lt_of_le_of_lt zero_le hlt
  rw [Finset.sum_range_succ', he0, one_smul, Nat.sub_zero] at hrel
  have hsum : w (∑ j ∈ Finset.range n, e (j + 1) • φ ^ (n - (j + 1))) < w φ ^ n := by
    refine Valuation.map_sum_lt w (pow_ne_zero _ hpos.ne') fun j hj => ?_
    have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
    rw [Algebra.smul_def, map_mul, map_pow]
    calc w (algebraMap k K (e (j + 1))) * w φ ^ (n - (j + 1))
        ≤ γ ^ (j + 1) * w φ ^ (n - (j + 1)) := by gcongr; exact hMappedCoeffBound _ hj'
      _ < w φ ^ (j + 1) * w φ ^ (n - (j + 1)) := by
          have h1 : γ ^ (j + 1) < w φ ^ (j + 1) := pow_lt_pow_left₀ hlt zero_le (Nat.succ_ne_zero j)
          exact MulPosStrictMono.mul_lt_mul_of_pos_right (pow_pos hpos _) h1
      _ = w φ ^ n := by rw [← pow_add]; congr 1; omega
  have heq : φ ^ n = -∑ j ∈ Finset.range n, e (j + 1) • φ ^ (n - (j + 1)) := eq_neg_of_add_eq_zero_right hrel
  have := congrArg w heq
  rw [Valuation.map_neg, map_pow] at this
  exact hsum.ne this.symm

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
