/- Reading edition
Bounds finite families of integer vectors by their coordinate image sizes and controls a
power by an exponential under a factorial inequality. The hypothesis `hIndexJ` is that
factorial inequality, not an index fact.
-/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.CountingEstimates
open Fintype (card)

theorem card_le_pow_of_coord_image_card_le {σ : Type} [Fintype σ] (S : Finset (σ → ℤ)) (B : ℕ)
    (h : ∀ i, (S.image fun p => p i).card ≤ B) : S.card ≤ B ^ card σ := by
  classical
  have hsub : S ⊆ Fintype.piFinset fun i => S.image fun p => p i := by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ hp
  calc S.card ≤ (Fintype.piFinset fun i => S.image fun p => p i).card := Finset.card_le_card hsub
    _ = ∏ i, (S.image fun p => p i).card := Fintype.card_piFinset _
    _ ≤ B ^ (Finset.univ : Finset σ).card := Finset.prod_le_pow_card _ _ _ fun i _ => h i
    _ = B ^ card σ := by rw [Finset.card_univ]

theorem mul_pow_le_exp_div_of_factorial_mul_le {m : ℕ} {P c J : ℝ} (hm : m ≠ 0) (hP : 0 ≤ P) (hc : 0 < c)
    (hIndexJ : ((2 * m).factorial : ℝ) * P * c ^ 2 ≤ J) : (P * J) ^ m ≤ Real.exp (J / c) := by
  have hF : (1 : ℝ) ≤ (2 * m).factorial :=
      by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hJNonneg : 0 ≤ J := le_trans (by positivity) hIndexJ
  have hx : 0 ≤ J / c := div_nonneg hJNonneg hc.le
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (x := J / c) hx (2 * m))
  rw [le_div_iff₀ (by positivity)]
  have hPJ : 0 ≤ P * J := mul_nonneg hP hJNonneg
  have key : ((2 * m).factorial : ℝ) * (P * J) ≤ (J / c) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hIndexJ hJNonneg]
  calc (P * J) ^ m * ((2 * m).factorial : ℝ) ≤ (P * J) ^ m * ((2 * m).factorial : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hF hm) (pow_nonneg hPJ _)
    _ = (((2 * m).factorial : ℝ) * (P * J)) ^ m := by ring
    _ ≤ ((J / c) ^ 2) ^ m := pow_le_pow_left₀ (mul_nonneg (by positivity) hPJ) key m
    _ = (J / c) ^ (2 * m) := by rw [← pow_mul]

end ArithBounds.CountingFieldsBounds2.CountingEstimates

end

end
