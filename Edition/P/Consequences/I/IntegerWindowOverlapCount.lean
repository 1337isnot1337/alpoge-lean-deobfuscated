/- Reading edition
Shows that at most r starting indices in a finite range give a half-open integer interval
of length r containing a fixed integer.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticResults.SumProduct2.IntegerWindowCounting
open Finset

theorem card_filter_crossing_le (R r : ℕ) (a Z : ℤ) :
    #((range R).filter fun j : ℕ => a + (j : ℤ) < Z ∧ Z ≤ a + (j : ℤ) + r) ≤ r := by
  calc #((range R).filter fun j : ℕ => a + (j : ℤ) < Z ∧ Z ≤ a + (j : ℤ) + r) ≤ #(range r) := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => (Z - a - (j : ℤ) - 1).toNat) ?_ ?_
        · intro j hj
          simp at hj ⊢
          omega
        · intro j hj k hk h
          simp at hj hk h
          omega
    _ = r := Finset.card_range r

end ArithmeticResults.SumProduct2.IntegerWindowCounting
