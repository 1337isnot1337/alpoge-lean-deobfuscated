/- Reading edition
Encodes mutually exclusive Boolean flags by optional Boolean states and eliminates bounded
state sums in favor of explicit branch cardinality constraints.
-/

module

public import P.Auxiliary.T.TruncatedProductsAndSeparationRank

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
open W (F)

lemma bool_indicator_eq_one_iff2 (p : Prop) : (indicator2 p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma exists_unique_branch_state (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : TriState, ∀ c, a c = indicator2 (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← bool_indicator_eq_one_iff2 (s = some c), ← bool_indicator_eq_one_iff2 (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma sum_state_indicator_eq_count_indicator (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → TriState, (indicator2 (boundedBranchCounts σ st) * indicator2 (∀ v c, a v c = indicator2 (st v = some c)) : LaurentPoly) =
      indicator2 (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => exists_unique_branch_state (a v) (h v)
  have e : ∀ st : V → TriState, (∀ v c, a v c = indicator2 (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (indicator2 (boundedBranchCounts σ _))]
  rw [sum_indicator_eq_mul_right s fun st => indicator2 (boundedBranchCounts σ st)]
  refine bool_indicator_congr (forall_congr' fun c => ?_)
  simp only [hs _ c, bool_indicator_eq_one_iff2]

lemma sum_bounded_states_eq_sum_flags [Fintype B] (σ : ℕ) (g : V → TriState → LaurentPoly) (g' : V → (Bool ⊕ B → F) → LaurentPoly)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → TriState, indicator2 (boundedBranchCounts σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, indicator2 (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum_prod_pi, prod_mul_distrib, prod_boolIndicator, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [sum_state_indicator_eq_count_indicator σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma sum_split_assignment {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → LaurentPoly) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end AuxiliaryTheory.SignedSumProduct
