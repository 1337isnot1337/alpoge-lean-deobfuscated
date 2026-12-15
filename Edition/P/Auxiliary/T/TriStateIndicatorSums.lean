/- Reading edition
Characterizes Boolean indicators equal to one, encodes non-conflicting bit pairs uniquely
as optional Booleans, and rewrites sums over tri-state assignments with branch-count
bounds as sums over indicator vectors.
-/

module
public import P.Auxiliary.L.LowRankTensorDecompositions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
open W (F)

lemma bool_indicator_eq_one_iff2 (p : Prop) : (indicator2 p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [indicator2, hp]

lemma exists_unique_branch_state (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : TriState, ∀ c, a c = indicator2 (s = some c) := by
  simp only [indicator_eq_one_eq_self, Bool.forall_bool, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

lemma sum_state_indicator_eq_count_indicator (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → TriState, (indicator2 (boundedBranchCounts σ st) * indicator2 (∀ v c, a v c = indicator2 (st v = some c)) : LaurentPoly) =
      indicator2 (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => exists_unique_branch_state (a v) (h v)
  have key : ∀ st : V → TriState, (∀ v c, a v c = indicator2 (st v = some c)) ↔ st = s := fun st =>
    ⟨fun H => funext fun v => hu v _ (H v), by rintro rfl; exact hs⟩
  simp_rw [bool_indicator_congr (key _), mul_comm (indicator2 (boundedBranchCounts σ _) : LaurentPoly), sum_indicator_eq_mul_right]
  refine bool_indicator_congr (forall_congr' fun c => ?_)
  simp_rw [hs, bool_indicator_eq_one_iff2]

lemma sum_bounded_states_eq_sum_flags [Fintype B] (σ : ℕ) (g : V → TriState → LaurentPoly) (g' : V → (Bool ⊕ B → F) → LaurentPoly)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → TriState, indicator2 (boundedBranchCounts σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, indicator2 (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  calc ∑ st : V → TriState, indicator2 (boundedBranchCounts σ st) * ∏ v, g v (st v)
      = ∑ st : V → TriState, ∑ β : V → Bool ⊕ B → F,
          indicator2 (boundedBranchCounts σ st) * indicator2 (∀ v c, β v (.inl c) = indicator2 (st v = some c)) * ∏ v, g' v (β v) := by
        refine sum_congr rfl fun st _ => ?_
        simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, prod_boolIndicator, mul_assoc]
    _ = ∑ β : V → Bool ⊕ B → F, (∑ st : V → TriState,
          indicator2 (boundedBranchCounts σ st) * indicator2 (∀ v c, β v (.inl c) = indicator2 (st v = some c))) * ∏ v, g' v (β v) := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun β _ => ?_
        by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
        · exact congrArg (· * _) (sum_state_indicator_eq_count_indicator σ (fun v c => β v (.inl c)) hb)
        · push Not at hb
          obtain ⟨v, h1, h2⟩ := hb
          rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma sum_split_assignment {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → LaurentPoly) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  let e : (Q → R ⊕ U × C → F) ≃ (Q → R → F) × (Q × U → C → F) :=
    { toFun := fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b)))
      invFun := fun p q => Sum.elim (p.1 q) fun x => p.2 (q, x.1) x.2
      left_inv := fun ω => by funext q x; rcases x with r | ⟨u, c⟩ <;> rfl
      right_inv := fun p => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ω => rfl

end
end AuxiliaryTheory.SignedSumProduct
