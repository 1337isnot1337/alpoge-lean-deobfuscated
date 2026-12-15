/- Reading edition
Combines pointwise powerful part bounds, radical submultiplicativity and consecutive
product radical growth to obtain an upper bound of order n^(2+ε).
-/

module
public import P.Arithmetic.C.ConsecutivePowerfulPartProductBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

namespace RadicalToPowerfulPartProductBound

theorem powerful_prod_mul_radical_sq_le (hB : PowerfulPartRadicalSquareBound) (hR : NaturalRadicalProductBound) (n k : ℕ) :
    (∏ m ∈ Finset.Ioc n (n + k), squarefullPart m) * abcRadical (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 ≤
      (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
  have h1 : (∏ m ∈ Finset.Ioc n (n + k), squarefullPart m) *
      (∏ m ∈ Finset.Ioc n (n + k), abcRadical m) ^ 2 ≤ (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun m hm => hB m ?_
    exact lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_Ioc.mp hm).1
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) h1
  exact hR _ id

theorem consecutive_prod_le_scaled_pow (n k : ℕ) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ioc n (n + k), m ≤ ((1 + k) * n) ^ k := by
  have h := Finset.prod_le_pow_card (Finset.Ioc n (n + k)) (fun m => m) ((1 + k) * n)
    (fun m hm => by
      have := (Finset.mem_Ioc.mp hm).2
      nlinarith)
  simpa [Nat.card_Ioc] using h

theorem radical_pow_sq_mul_growth_eq (n : ℝ) (hn : 0 < n) (k : ℕ) (ε : ℝ) :
    (n ^ ((k : ℝ) - 1 - ε / 2)) ^ 2 * n ^ (2 + ε) = n ^ (2 * k) := by
  rw [← Real.rpow_natCast (n ^ _), ← Real.rpow_mul hn.le, ← Real.rpow_add hn,
    ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

end RadicalToPowerfulPartProductBound

open RadicalToPowerfulPartProductBound in
theorem powerful_part_prod_bound_of_radical : RadicalToPowerfulPartProductBound := by
  intro hB hR hS k hk ε hε
  obtain ⟨c, hc, hComparison5⟩ := hS k hk (ε / 2) (by positivity)
  refine ⟨((1 + k : ℝ) ^ (2 * k)) / c ^ 2, fun n hn => ?_⟩
  have hnNonneg : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  have hMemRadical := hComparison5 n hn
  have hRBound : (0 : ℝ) < abcRadical P := lt_of_lt_of_le (by positivity) hMemRadical
  have hMainBound : ((∏ m ∈ Finset.Ioc n (n + k), squarefullPart m : ℕ) : ℝ) * (abcRadical P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast powerful_prod_mul_radical_sq_le hB hR n k
  have hPBound3 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast consecutive_prod_le_scaled_pow n k hn
  have hP2 : (P : ℝ) ^ 2 ≤ ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hPBound3 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
        rw [← radical_pow_sq_mul_growth_eq (n : ℝ) hnNonneg k ε, ← hx]
        field_simp
  have hcx : (c * x) ^ 2 ≤ (abcRadical P : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMemRadical 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), squarefullPart m : ℕ) : ℝ) * (abcRadical P : ℝ) ^ 2 ≤
      ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (abcRadical P : ℝ) ^ 2 :=
    hMainBound.trans (hP2.trans (mul_le_mul_of_nonneg_left hcx (by positivity)))
  have := le_of_mul_le_mul_right hfin (pow_pos hRBound 2)
  simpa using this

end ArithmeticCore.ExplicitTowerInstances
