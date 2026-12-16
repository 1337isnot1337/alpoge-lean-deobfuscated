/- Reading edition
For n > 0 and a nonzero scheme slice, bounds log support sizes on row, column and path
coordinates using balanced words, entropy and class words. Derives dyadic scale estimates.
-/

module

public import P.Auxiliary.S.SchemeSlicePermutationSymmetries

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates

section BinaryTensor
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem log_support_card_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logCoordSupportCard T v := Real.log_natCast_nonneg _

theorem log_support_card_le_of_cover (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : logCoordSupportCard T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [logCoordSupportCard, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem le_log_support_card_of_injective {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ logCoordSupportCard T v :=
  log_natCast_mono (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end BinaryTensor

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : PathScheme BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

theorem card_words_eq_exp_mul_log (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem nonempty_of_scheme_slice_ne_zero (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (BalancedWord I j) :=
  let ⟨r, i, ω, _⟩ := exists_admissible_of_slice_ne_zero h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem column_log_support_card_le (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) :
    logCoordSupportCard (schemeSlice s I E j n τ) (.inl false) ≤ n * logBalancedWordCount I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := nonempty_of_scheme_slice_ne_zero hn h
  refine log_support_card_le_of_cover h (univ : Finset ((Fin n → BalancedWord I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).classWord ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, card_words_eq_exp_mul_log, card_words_eq_exp_mul_log, Real.exp_add, logBalancedWordCount]

private theorem row_log_support_le_of_cover (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, labelCount (fun a => a) r = trueRowMultiplicity τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    logCoordSupportCard (schemeSlice s I E j n τ) (.inl true) ≤ n * logBalancedWordCount I j + c := by
  obtain ⟨-, -, _⟩ := nonempty_of_scheme_slice_ne_zero hn h
  refine log_support_card_le_of_cover h ((univ : Finset (Fin n → BalancedWord I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).classWord ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, card_words_eq_exp_mul_log, Real.exp_add, logBalancedWordCount]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem row_log_support_le_entropy (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) :
    logCoordSupportCard (schemeSlice s I E j n τ) (.inl true) ≤ n * logBalancedWordCount I j + n * ∑ r, Real.negMulLog (trueRowMultiplicity τ r / n) := by
  classical
  exact row_log_support_le_of_cover hn h {r | labelCount (fun a => a) r = trueRowMultiplicity τ} (by simp)
    (card_type_class_le_exp_entropy hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem row_log_support_le_log_card (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) :
    logCoordSupportCard (schemeSlice s I E j n τ) (.inl true) ≤ n * logBalancedWordCount I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := nonempty_of_scheme_slice_ne_zero hn h
  exact row_log_support_le_of_cover hn h univ (by simp) (card_words_eq_exp_mul_log ρ n).le

theorem balanced_log_count_le_row_support (h : schemeSlice s I E j n τ ≠ 0) : n * logBalancedWordCount I j ≤ logCoordSupportCard (schemeSlice s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := exists_admissible_of_slice_ne_zero h
  have := le_log_support_card_of_injective (T := schemeSlice s I E j n τ) (fun ω : Fin n → BalancedWord I j => sliceAssignment s E r i ω (.inl true))
    (fun _ _ e => (row_assignment_eq_imp e).2) fun ω => ⟨_, ho.slice_apply_ne_zero ω, rfl⟩
  simpa [logBalancedWordCount] using this

theorem path_log_support_card_le (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) (e : E) :
    logCoordSupportCard (schemeSlice s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, colCount τ c * logClassWordCount (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := nonempty_of_scheme_slice_ne_zero hn h
  let classWords : κ → Finset (ClassWord I j) := fun c => univ.image (BalancedWord.classWord (s.x c e))
  let W : Finset (Fin n → κ) := {i | labelCount (fun a => a) i = colCount τ}
  refine log_support_card_le_of_cover h (W.sigma fun i => Fintype.piFinset fun k => classWords (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    refine ⟨⟨i, fun k => (ω k).classWord (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.col, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have hCardEqExp (c : κ) : (#(classWords c) : ℝ) = Real.exp (logClassWordCount (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have hPiCardEq : ∀ i ∈ W, (#(Fintype.piFinset fun k => classWords (i k)) : ℝ) =
        Real.exp (∑ c, colCount τ c * logClassWordCount (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => hCardEqExp (i k), ← Real.exp_sum,
        sum_eq_sum_mul_count (fun a => a) i fun c => logClassWordCount (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl hPiCardEq, sum_const, nsmul_eq_mul, Real.exp_add, ← card_words_eq_exp_mul_log]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem dyadic_scale_sq (j : ℕ) : dyadicScale j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem dyadic_scale_sq_le_two (j : ℕ) : dyadicScale j ^ 2 ≤ 2 := by
  rw [dyadic_scale_sq]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem dyadic_scale_le_two (j : ℕ) : dyadicScale j ≤ 2 := by nlinarith [dyadic_scale_sq_le_two j, dyadic_scale_pos j]

theorem log_balanced_count_mul_dyadic_scale_sq_le (I : Finset BinaryIndex) (j : ℕ) : logBalancedWordCount I j * dyadicScale j ^ 2 ≤ 2 * Real.log (Fintype.card (BinaryAssignment I)) := by
  have h : logBalancedWordCount I j ≤ 2 ^ j * Real.log (Fintype.card (BinaryAssignment I)) := by
    have := log_natCast_mono (Fintype.card_le_of_injective (fun ω : BalancedWord I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [dyadic_scale_sq]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates
