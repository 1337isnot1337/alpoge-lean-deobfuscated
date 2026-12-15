/- Reading edition
Proves that rationals of the form 2^k·z are closed under sums, differences and products,
evaluates indicators and products, and bounds threshold-weighted sums over tri-state
assignments.
-/

module
public import P.Auxiliary.L.LaurentNormAndPrefixEvaluation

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
  · exact ⟨1, by simp [bool_indicator_of_true hp]⟩
  · exact ⟨0, by simp [bool_indicator_of_false hp]⟩

lemma isDyadicMultiple_sum {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, IsDyadicMultiple k (f j)) : IsDyadicMultiple k (∑ j ∈ s, f j) :=
  sum_induction f (IsDyadicMultiple k) (fun _ _ => isDyadicMultiple_add) isDyadicMultiple_zero h

lemma isDyadicMultiple_prod (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, IsDyadicMultiple (k j) (f j)) :
    IsDyadicMultiple (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj]; exact isDyadicMultiple_mul (h j) ih
end

private lemma ev_one : ev 1 = 1 := by exact_mod_cast ev_intCast 1

private lemma ev_zero3 : ev 0 = 0 := by exact_mod_cast ev_intCast 0

lemma ev_boolIndicator (p : Prop) : ev (indicator2 p) = indicator2 p := by
  by_cases hp : p
  · rw [bool_indicator_of_true hp, bool_indicator_of_true hp, ev_one]
  · rw [bool_indicator_of_false hp, bool_indicator_of_false hp, ev_zero3]

lemma ev_prod {ι : Type} (s : Finset ι) (f : ι → LaurentPoly) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [ev_one]
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, ev_mul, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_triState {K : Type} [AddCommMonoid K] (f : TriState → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_triState_expand (w : (U → Bool) → ℚ) (g : U → TriState → ℚ) :
    ∑ st : U → TriState, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have key : ∀ S : U → Bool, ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ st : U → TriState, indicator2 (S = fun u => decide (st u = some false)) * ∏ u, g u (st u) := by
    intro S
    have hf : ∀ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
        ∑ t, indicator2 (S u = decide (t = some false)) * g u t := by
      intro u
      rw [sum_triState, sum_triState (fun t => indicator2 (S u = decide (t = some false)) * g u t)]
      cases S u <;> simp; ring
    simp_rw [hf]
    rw [← sum_prod_pi]
    refine sum_congr rfl fun st _ => ?_
    rw [prod_mul_distrib, prod_boolIndicator]
    congr 1
    exact bool_indicator_congr funext_iff.symm
  symm
  simp_rw [key, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp_rw [mul_left_comm (w _)]
  exact sum_indicator_eq_mul_right _ (fun S => w S * ∏ u, g u (st u))

lemma abs_sum_threshold_le {e : ℕ} (g : U → TriState → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → TriState, indicator2 (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := sum_triState_expand (fun S : U → Bool => (indicator2 (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  rw [hw]
  set ε : ℚ := 1 / 2 ^ e with hε
  have hε0 : 0 ≤ ε := by positivity
  have hEpsilonLeOne : ε ≤ 1 := by rw [hε]; exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hfac : ∀ (S : U → Bool) u,
      |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 * cond (S u) ε 1 := by
    intro S u
    cases S u
    · simp only [cond_false, mul_one]
      linarith [abs_sub (∑ t, g u t) (g u (some false)), hI u, hE u]
    · simp only [cond_true]
      linarith [hE u]
  have hIndicatorProductBound : ∀ S : U → Bool,
      |(indicator2 (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
        ≤ 2 ^ card U * ε ^ σ := by
    intro S
    by_cases h : σ < #{u | S u = true}
    · rw [bool_indicator_of_true h, one_mul, abs_prod]
      calc ∏ u, |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
          ≤ ∏ u, 2 * cond (S u) ε 1 := by gcongr with u; exact hfac S u
        _ = 2 ^ card U * ε ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ]
          congr 1
          simp [cond_eq_ite, prod_ite, prod_const]
        _ ≤ 2 ^ card U * ε ^ σ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hEpsilonLeOne h.le) (by positivity)
    · rw [bool_indicator_of_false h, zero_mul, abs_zero]
      positivity
  calc _ ≤ ∑ S : U → Bool,
        |(indicator2 (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : U → Bool, 2 ^ card U * ε ^ σ := sum_le_sum fun S _ => hIndicatorProductBound S
    _ = 2 ^ (2 * card U) / 2 ^ (e * σ) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hε,
        show 2 * card U = card U + card U by ring, pow_add, pow_mul]
      push_cast
      ring

lemma isDyadicMultiple_prod_of_many_true {b ζ : ℕ} (g : U → TriState → ℚ) (hI : ∀ u, IsDyadicMultiple 0 (∑ t, g u t))
    (hE : ∀ u, IsDyadicMultiple (-b) (g u (some false))) (hDataZ : ∀ u, IsDyadicMultiple ζ (g u (some true))) (st : U → TriState)
    (hσ : σ < #{u | st u = some true}) : IsDyadicMultiple (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk : ∀ u, IsDyadicMultiple ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    intro u
    have hZ' : IsDyadicMultiple (-b) (g u (some true)) := isDyadicMultiple_of_le (hDataZ u) (by omega)
    have hI' : IsDyadicMultiple (-b) (∑ t, g u t) := isDyadicMultiple_of_le (hI u) (by omega)
    match h : st u with
    | none =>
      rw [if_neg (by simp), zero_sub]
      have hn : g u none = ∑ t, g u t - (g u (some true) + g u (some false)) := by
        rw [sum_triState]; ring
      rw [hn]
      exact isDyadicMultiple_sub hI' (isDyadicMultiple_add hZ' (hE u))
    | some false =>
      rw [if_neg (by simp), zero_sub]
      exact hE u
    | some true =>
      rw [if_pos rfl]
      exact isDyadicMultiple_of_le (hDataZ u) (by omega)
  refine isDyadicMultiple_of_le (isDyadicMultiple_prod univ hk) ?_
  rw [sum_sub_distrib, sum_const, card_univ, ← sum_filter, sum_const]
  have : (σ : ℤ) ≤ #{u | st u = some true} := by exact_mod_cast hσ.le
  simp only [nsmul_eq_mul]
  nlinarith

lemma one_eq_indicator_split (n : Bool → ℕ) :
    (1 : ℚ) = indicator2 (∀ b, n b ≤ σ) + indicator2 (σ < n false) + indicator2 (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold indicator2
  split_ifs <;> first | (exfalso; omega) | norm_num

end
end AuxiliaryTheory.SignedSumProduct.RankLowerBound
