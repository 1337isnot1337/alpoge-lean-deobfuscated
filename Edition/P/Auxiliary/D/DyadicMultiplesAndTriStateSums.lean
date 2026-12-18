/- Reading edition
For tri-state rows with |sum| ≤ 1 and |false entry| ≤ 2^(−e), bounds the absolute sum of
products with >σ false entries by 2^(2|U|−eσ). For integral row sums and dyadic divisibility
conditions, products with >σ true entries are integer multiples of 2^(ζσ−b|U|).
-/

module

public import P.Auxiliary.W.WeightedLaurentNormsAndTruncation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.RankLowerBound
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma isDyadicMultiple_of_le (h : IsDyadicMultiple k a) (hk : k' ≤ k) : IsDyadicMultiple k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma isDyadicMultiple_zero : IsDyadicMultiple k 0 := ⟨0, by simp⟩

lemma isDyadicMultiple_add (h : IsDyadicMultiple k a) (h' : IsDyadicMultiple k b) : IsDyadicMultiple k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma isDyadicMultiple_sub (h : IsDyadicMultiple k a) (h' : IsDyadicMultiple k b) : IsDyadicMultiple k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma isDyadicMultiple_mul (h : IsDyadicMultiple k a) (h' : IsDyadicMultiple k' b) : IsDyadicMultiple (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma isDyadicMultiple_boolIndicator (p : Prop) : IsDyadicMultiple 0 (indicator2 p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma isDyadicMultiple_sum {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, IsDyadicMultiple k (f j)) : IsDyadicMultiple k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => isDyadicMultiple_add) isDyadicMultiple_zero h

lemma isDyadicMultiple_prod (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, IsDyadicMultiple (k j) (f j)) :
    IsDyadicMultiple (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact isDyadicMultiple_mul (h j) ih
end

lemma ev_boolIndicator (p : Prop) : ev (indicator2 p) = indicator2 p := by
  by_cases hp : p
  · simpa [hp] using ev_intCast 1
  · simpa [hp] using ev_intCast 0

lemma ev_prod {ι : Type} (s : Finset ι) (f : ι → LaurentPoly) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using ev_intCast 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, ev_mul, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_triState {K : Type} [AddCommMonoid K] (f : TriState → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_triState_expand (w : (U → Bool) → ℚ) (g : U → TriState → ℚ) :
    ∑ st : U → TriState, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, indicator2 (v = decide (t = some false)) * g u t := fun u v => by
    rw [sum_triState, sum_triState]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum_prod_pi, prod_mul_distrib, prod_boolIndicator, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum_indicator_eq_mul_right]

lemma abs_sum_threshold_le {e : ℕ} (g : U → TriState → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → TriState, indicator2 (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := sum_triState_expand (fun S => indicator2 (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have hIndicatorBound : ∀ S : U → Bool, |indicator2 (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [bool_indicator_of_false hσ, zero_mul, abs_zero]; positivity
    rw [bool_indicator_of_true hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => hIndicatorBound S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma isDyadicMultiple_prod_of_many_true {b ζ : ℕ} (g : U → TriState → ℚ) (hI : ∀ u, IsDyadicMultiple 0 (∑ t, g u t))
    (hE : ∀ u, IsDyadicMultiple (-b) (g u (some false))) (hTrue : ∀ u, IsDyadicMultiple ζ (g u (some true))) (st : U → TriState)
    (hσ : σ < #{u | st u = some true}) : IsDyadicMultiple (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, IsDyadicMultiple (-b) (g u none) := fun u => by
    have := isDyadicMultiple_sub (isDyadicMultiple_of_le (hI u) (by omega)) (isDyadicMultiple_add (isDyadicMultiple_of_le (hTrue u) (by omega)) (hE u))
    rwa [sum_triState, add_sub_cancel_right] at this
  have hfac : ∀ u, IsDyadicMultiple ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact isDyadicMultiple_of_le (hTrue u) (by simp)
  refine isDyadicMultiple_of_le (isDyadicMultiple_prod univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma one_eq_indicator_split (n : Bool → ℕ) :
    (1 : ℚ) = indicator2 (∀ b, n b ≤ σ) + indicator2 (σ < n false) + indicator2 (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end AuxiliaryTheory.SignedSumProduct.RankLowerBound
