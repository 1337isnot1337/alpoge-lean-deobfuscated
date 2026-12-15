/- Reading edition
Derives a product bound for a counting parameter from polynomial growth estimates and
handles the separate case controlled by the final weight.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.BigradedPowerBounds.C
open IntermediateField UniformBounds2 Set Filter Finset

theorem cone2 {k K σ : Type} [Field k] [Field K] [Algebra k K] {z : σ → K} (fg : FinitelyGeneratedExtension k K) (tb : IsTranscendenceBasis k z) (hAlgebraic39 : FinitenessOverClosure k K) :
    FinitelyGeneratedExtension k (RatFunc K) ∧ IsTranscendenceBasis k (Option.elim · RatFunc.X (algebraMap K (RatFunc K) ∘ z)) ∧ FinitenessOverClosure k (RatFunc K) := by
  refine ⟨fg.trans (fg_def.2 ⟨_, finite_singleton _, RatFunc.adjoin_X⟩), ?_, fun a h => ?_⟩
  · have x : IsTranscendenceBasis K fun _ : Unit => (RatFunc.X : RatFunc K) := (algebraicIndependent_unique_type_iff.2 RatFunc.transcendental_X).isTranscendenceBasis_iff_isAlgebraic.2
      ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, by rw [range_const, RatFunc.adjoin_X]; exact mem_top⟩ : adjoin K (Set.range fun _ : Unit => (RatFunc.X : RatFunc K))))⟩
    convert (isTranscendenceBasis_equiv (Equiv.optionEquivSumPUnit σ)).2 (isTranscendenceBasis_sum_elim tb x) using 1
    exact funext fun o => by cases o <;> rfl
  · obtain ⟨c, rfl⟩ : ∃ c, a = RatFunc.C c := by_contra fun n => RatFunc.transcendental_of_ne_C a n (h.tower_top K)
    obtain ⟨t, rfl⟩ := mem_bot.1 (hAlgebraic39 c ((isAlgebraic_algebraMap_iff (algebraMap K (RatFunc K)).injective).1 h))
    exact mem_bot.2 ⟨t, IsScalarTower.algebraMap_apply k K _ t⟩
theorem le_mul_of_div_lower_bound {l C J j N : ℕ} (h : 2 * C < l) (q : l ≤ C * (j * (2 * l * J) / N + 1)) : N ≤ j * (4 * C * J) := by
  have a := Nat.mul_le_mul_left C (Nat.div_mul_le_self (j * (2 * l * J)) N)
  have b := Nat.mul_le_mul_right N q
  have c := Nat.mul_le_mul_right N h.le
  exact Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.zero_lt_of_lt h)
theorem size (n : ℕ) : (n + 1).factorial * ((n + 1) * 2 ^ (2 * (n + 1 + 2) ^ 2) * (8 * (32 * (n + 3) ^ 3))) ^ (n + 1) ≤ 2 ^ (4 * (n + 3) ^ 3) := by
  have a : n + 3 ≤ 2 ^ (n + 3) := Nat.lt_two_pow_self.le
  have b : n + 1 ≤ 2 ^ (n + 3) := by omega
  calc _ ≤ (2 ^ (n + 3)) ^ (n + 1) * (2 ^ (n + 3) * 2 ^ (2 * (n + 1 + 2) ^ 2) * (2 ^ 3 * (2 ^ 5 * (2 ^ (n + 3)) ^ 3))) ^ (n + 1) :=
        Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left b _))
          (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ b) (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left a 3)))) _)
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)])
theorem count2 {n l J : ℕ} {β r : ℕ → ℕ} (hBetaPos : ∀ d, 0 < β d) (hJPos8 : 0 < J) (lo : ∀ i > 0, l * (i * J) ^ (n + 1) ≤ (n + 1).factorial * r i)
    (up : ∃ᶠ i : ℕ in atTop, (r i : ℝ) ≤ ∏ d ∈ range (n + 1), ((n + 1 : ℕ) * 2 ^ (2 * (n + 1 + 2) ^ 2) * i / ((4 * (32 * (n + 3) ^ 3 * β d) * J : ℕ) : ℝ)⁻¹ + 1)) :
    l ≤ 2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ range (n + 1), β d := by
  obtain ⟨i, h, i0⟩ := (up.and_eventually (eventually_gt_atTop 0)).exists
  simp only [div_inv_eq_mul] at h
  replace h : r i ≤ ∏ d ∈ range (n + 1), ((n + 1) * 2 ^ (2 * (n + 1 + 2) ^ 2) * i * (4 * (32 * (n + 3) ^ 3 * β d) * J) + 1) := by exact_mod_cast h
  refine Nat.le_of_mul_le_mul_right ((lo i i0).trans ((Nat.mul_le_mul_left _ (h.trans (prod_le_prod (g := fun d =>
    (n + 1) * 2 ^ (2 * (n + 1 + 2) ^ 2) * (8 * (32 * (n + 3) ^ 3)) * β d * (i * J)) fun d _ => ?_))).trans ?_)) (pow_pos (mul_pos i0 hJPos8) _)
  · have := hBetaPos d
    exact (Nat.add_le_add_left (show 0 < (n + 1) * 2 ^ (2 * (n + 1 + 2) ^ 2) * i * (4 * (32 * (n + 3) ^ 3 * β d) * J) by positivity) _).trans_eq (by
      generalize (n + 1) * 2 ^ (2 * (n + 1 + 2) ^ 2) = A
      generalize 32 * (n + 3) ^ 3 = C
      ring)
  · rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_range, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size n))
theorem product_bound_of_last_weight_bound {n l : ℕ} {β : ℕ → ℕ} (hBetaPos : ∀ d, 0 < β d) (h : l ≤ 2 * (32 * (n + 3) ^ 3 * β n)) : l ≤ 2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ range (n + 1), β d := by
  rw [← mul_assoc] at h
  refine h.trans (Nat.mul_le_mul (le_trans ?_ (size n)) (single_le_prod (fun d _ => hBetaPos d) (self_mem_range_succ n)))
  exact (((Nat.mul_le_mul_right _ (by norm_num)).trans (Nat.le_mul_of_pos_left _ (by positivity))).trans (Nat.le_self_pow n.succ_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))

end UniformPoints2.BigradedPowerBounds.C
