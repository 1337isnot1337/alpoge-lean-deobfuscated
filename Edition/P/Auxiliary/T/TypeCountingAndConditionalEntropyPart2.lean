/- Reading edition
Develops counting of letter multiplicities and joint types, defining a conditional entropy
quantity and bounding sums of products, type classes and grouped sums by exponentials of
entropies.
-/

module

public import P.Auxiliary.L.LabelCountsAndFrequencyRestrictionPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MatrixConstruction2
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem log_natCast_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

omit [Fintype A] in
theorem exists_perm_of_counts_eq {a b : Fin n → A} (h : left_independent_input_proof (fun x => x) a = left_independent_input_proof (fun x => x) b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, a (σ k) = b k := by
  classical
  exact ⟨_, Equiv.ofFiberEquiv_map fun l => Fintype.equivOfCardEq
    (by simpa [Fintype.card_subtype, left_independent_input_proof] using (congrFun h l).symm)⟩

omit [Fintype A] [Fintype B] in
theorem count_eq_of_iff {L L' : Type} {c : A → L} {c' : B → L'} {a : Fin n → A} {b : Fin n → B}
    {l : L} {l' : L'}
    (h : ∀ k, c (a k) = l ↔ c' (b k) = l') : left_independent_input_proof c a l = left_independent_input_proof c' b l' := by
  unfold left_independent_input_proof; congr 1; ext k; simp [h]

omit [Fintype A] in
theorem counts_comp_perm {L : Type} (c : A → L) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    left_independent_input_proof c (fun k => a (σ k)) = left_independent_input_proof c a := by
  funext l; unfold left_independent_input_proof; exact card_equiv σ (by simp)

theorem sum_counts_eq_length (a : Fin n → A) : ∑ l, left_independent_input_proof (fun x => x) a l = n := by
  have := sum_eq_sum_mul_count (fun x => x) a fun _ => (1 : ℝ)
  simp at this; exact_mod_cast this.symm

def jointMultiplicity (r : Fin n → A) (i : Fin n → B) (a : A) (b : B) : ℕ :=
  left_independent_input_proof (fun x => x) (fun k => (r k, i k)) (a, b)

theorem sum_eq_sum_mul_joint_count (r : Fin n → A) (i : Fin n → B) (f : A → B → ℝ) :
    ∑ k, f (r k) (i k) = ∑ a, ∑ b, f a b * jointMultiplicity r i a b := by
  simpa [jointMultiplicity, Fintype.sum_prod_type] using
    sum_eq_sum_mul_count (fun x => x) (fun k => (r k, i k)) fun p => f p.1 p.2

omit [Fintype A] [Fintype B] in
theorem joint_count_eq_zero_iff {r : Fin n → A} {i : Fin n → B} {a : A} {b : B} :
    jointMultiplicity r i a b = 0 ↔ ∀ k, r k = a → i k ≠ b := by
  simp [jointMultiplicity, left_independent_input_proof, filter_eq_empty_iff]

omit [Fintype A] in
theorem sum_joint_count_row (r : Fin n → A) (i : Fin n → B) (a : A) :
    ∑ b, jointMultiplicity r i a b = left_independent_input_proof (fun x => x) r a := by
  classical
  simp only [jointMultiplicity, left_independent_input_proof]
  rw [card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  congr 1; ext k; simp

omit [Fintype B] in
theorem sum_joint_count_col (r : Fin n → A) (i : Fin n → B) (b : B) :
    ∑ a, jointMultiplicity r i a b = left_independent_input_proof (fun x => x) i b := by
  rw [← sum_joint_count_row i r b]
  exact sum_congr rfl fun a _ => count_eq_of_iff fun k => by simp [and_comm]

omit [Fintype A] in
theorem sum_prod_le_one_of_row_sum_le_one (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) (h1 : ∀ a, ∑ b, p a b ≤ 1)
    (r : Fin n → A) (W : Finset (Fin n → B)) : ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ 1 :=
  calc ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ ∑ i : Fin n → B, ∏ k, p (r k) (i k) :=
        sum_le_univ_sum_of_nonneg fun i => prod_nonneg fun k _ => hp _ _
    _ = ∏ k, ∑ b, p (r k) b := (Fintype.prod_sum fun k b => p (r k) b).symm
    _ ≤ 1 := prod_le_one₀ (fun k _ => sum_nonneg fun b _ => hp _ _) fun k _ => h1 _

def weightedConditionalEntropy (w : A → B → ℝ) (n : ℕ) (π : A → B → ℕ) : ℝ :=
  n * (∑ a, ∑ b, (π a b / n * Real.log (w a b) + Real.negMulLog (π a b / n)) -
    ∑ a, Real.negMulLog ((∑ b, π a b : ℕ) / n))

theorem weighted_conditional_entropy_eq (w : A → B → ℝ) (hn : 0 < n) (π : A → B → ℕ) : weightedConditionalEntropy w n π =
    ∑ a, ∑ b, Real.log (w a b) * π a b -
      ∑ a, ∑ b, Real.log (π a b / (∑ b, π a b : ℕ)) * π a b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [weightedConditionalEntropy, mul_sub, mul_sum]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hm : (n : ℝ) * Real.negMulLog ((∑ b, π a b : ℕ) / n) =
      ∑ b, -Real.log ((∑ b, π a b : ℕ) / n) * π a b := by
    rw [← mul_sum, Real.negMulLog]; push_cast; field_simp
  rw [hm, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases Nat.eq_zero_or_pos (π a b) with h | h
  · simp [h]
  have hm0 : ((∑ b, π a b : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (h.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b))).ne'
  have hp : (π a b : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [Real.negMulLog, Real.log_div hp hn', Real.log_div hm0 hn', Real.log_div hp hm0]
  field_simp; ring

theorem sum_prod_le_exp_weighted_entropy (w : A → B → ℝ) (hn : 0 < n) (r : Fin n → A) (π : A → B → ℕ)
    (W : Finset (Fin n → B))
    (hπ : ∀ i ∈ W, jointMultiplicity r i = π) (hw : ∀ i ∈ W, ∀ k, 0 < w (r k) (i k)) :
    ∑ i ∈ W, ∏ k, w (r k) (i k) ≤ Real.exp (weightedConditionalEntropy w n π) := by
  have key : ∀ i ∈ W, ∏ k, w (r k) (i k) = Real.exp (weightedConditionalEntropy w n π) *
      ∏ k, (π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ) := fun i hi => by
    have hpos : ∀ k, 0 < (π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ) := fun k => by
      have h0 : 0 < π (r k) (i k) := Nat.pos_of_ne_zero fun h =>
        joint_count_eq_zero_iff.1 ((congrFun₂ (hπ i hi) _ _).trans h) k rfl rfl
      exact div_pos (by exact_mod_cast h0)
        (by exact_mod_cast h0.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)))
    have hl : ∑ k, Real.log (w (r k) (i k)) = weightedConditionalEntropy w n π +
        ∑ k, Real.log ((π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ)) := by
      rw [weighted_conditional_entropy_eq w hn, sum_eq_sum_mul_joint_count r i fun a b => Real.log (w a b),
        sum_eq_sum_mul_joint_count r i fun a b => Real.log ((π a b : ℝ) / ((∑ b, π a b : ℕ) : ℝ)), hπ i hi]
      ring
    rw [← prod_congr rfl fun k _ => Real.exp_log (hw i hi k), ← Real.exp_sum, hl, Real.exp_add,
      Real.exp_sum]
    exact congrArg _ (prod_congr rfl fun k _ => Real.exp_log (hpos k))
  rw [sum_congr rfl key, ← mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le (sum_prod_le_one_of_row_sum_le_one
    (fun a b => (π a b : ℝ) / ((∑ b, π a b : ℕ) : ℝ)) (fun a b => by positivity) (fun a => ?_) r W)
  rw [← sum_div, ← Nat.cast_sum]; exact div_self_le_one _

theorem card_type_class_le_exp_entropy (hn : 0 < n) (ν : B → ℕ) (W : Finset (Fin n → B))
    (hν : ∀ u ∈ W, left_independent_input_proof (fun x => x) u = ν) :
    (#W : ℝ) ≤ Real.exp (n * ∑ b, Real.negMulLog (ν b / n)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp [(Real.exp_pos _).le]
  have hs : ∑ b, ν b = n := by rw [← hν u hu]; exact sum_counts_eq_length u
  have := sum_prod_le_exp_weighted_entropy (fun (_ : Unit) (_ : B) => (1 : ℝ)) hn (fun _ => ()) (fun _ b => ν b) W
    (fun i hi => by
      ext ⟨⟩ b; rw [← congrFun (hν i hi) b]; simpa using sum_joint_count_col (fun _ => ()) i b)
    fun _ _ _ => one_pos
  simpa [weightedConditionalEntropy, hs, hn.ne'] using this

theorem sum_le_of_joint_count_fiber_bound (r : Fin n → A) (W : Finset (Fin n → B)) (f : (Fin n → B) → ℝ) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ i ∈ W, open Classical in ∑ i' ∈ W with jointMultiplicity r i' = jointMultiplicity r i, f i' ≤ M) :
    ∑ i ∈ W, f i ≤ (n + 1) ^ (Fintype.card A * Fintype.card B) * M := by
  classical
  let cl : (Fin n → B) → A → B → Fin (n + 1) := fun i a b => ⟨jointMultiplicity r i a b, count_lt_length_succ ..⟩
  rw [← sum_fiberwise W cl f]
  refine (sum_le_sum fun c _ => (?_ : _ ≤ M)).trans ?_
  · by_cases he : ∃ i ∈ W, cl i = c
    · obtain ⟨i, hIMem, rfl⟩ := he
      refine (sum_congr (filter_congr fun i' _ => ?_) fun _ _ => rfl).trans_le (h i hIMem)
      exact ⟨fun e => funext₂ fun a b => congrArg Fin.val (congrFun₂ e a b),
        fun e => funext₂ fun a b => Fin.ext (congrFun₂ e a b)⟩
    · exact (sum_eq_zero fun i hi => (he ⟨i, mem_filter.1 hi⟩).elim).trans_le hM
  · simp [Fintype.card_fun, ← pow_mul, mul_comm]

end AuxiliaryTheory.PlanarValuation.MatrixConstruction2
