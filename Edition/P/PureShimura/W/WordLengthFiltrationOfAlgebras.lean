/- Reading edition
Defines the filtration of an algebra by spans of products of at most d generators, proving
monotonicity, multiplicativity, commutation up to lower terms, and a bounded word spanning
set under power relations.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Submodule
section
variable {R A κ : Type} [CommRing R] [Ring A] [Algebra R A] (x : κ → A)
def wordFiltration (R : Type) [CommRing R] [Algebra R A] (d : ℕ) : Submodule R A :=
  span R {a | ∃ l : List κ, l.length ≤ d ∧ (l.map x).prod = a}
variable {x}
theorem list_prod_mem_wordFiltration (l : List κ) {d : ℕ} (h : l.length ≤ d) : (l.map x).prod ∈ wordFiltration x R d := subset_span ⟨l, h, rfl⟩
theorem mul_mem_wordFiltration {a b : A} {d e : ℕ} (h : a ∈ wordFiltration x R d) (h' : b ∈ wordFiltration x R e) : a * b ∈ wordFiltration x R (d + e) := by
  have := mul_mem_mul h h'
  rw [wordFiltration, wordFiltration, span_mul_span] at this
  refine span_mono ?_ this
  rintro _ ⟨_, ⟨l, a, rfl⟩, _, ⟨l', b, rfl⟩, rfl⟩
  exact ⟨l ++ l', by rw [List.length_append]; omega, by simp⟩
theorem wordSpan_mono {d e : ℕ} (h : d ≤ e) : wordFiltration x R d ≤ wordFiltration x R e := span_mono fun _ ⟨l, a, b⟩ => ⟨l, a.trans h, b⟩
theorem mem_wordFiltration_one (i : κ) : x i ∈ wordFiltration x R 1 := by simpa using list_prod_mem_wordFiltration (x := x) (R := R) [i] le_rfl
variable (monoElt : ∀ i j, x i * x j - x j * x i ∈ span R (Set.range x))
include monoElt
theorem perm_prod_sub_mem_lower {l l' : List κ} (h : l.Perm l') : ∀ d, l.length ≤ d + 1 → (l.map x).prod - (l'.map x).prod ∈ wordFiltration x R d := by
  induction h with
  | nil => simp
  | cons i p ih =>
    intro d h
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_sub]
    cases d with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ h))
      obtain rfl := p.nil_eq
      simp
    | succ d => exact wordSpan_mono (by omega) (mul_mem_wordFiltration (mem_wordFiltration_one i) (ih d (Nat.le_of_succ_le_succ h)))
  | swap i j l =>
    intro d h
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← sub_mul]
    exact wordSpan_mono (by simp at h; omega) (mul_mem_wordFiltration (span_le.2 (Set.range_subset_iff.2 mem_wordFiltration_one) (monoElt j i)) (list_prod_mem_wordFiltration l le_rfl))
  | trans p _ a b => exact fun d h => by simpa using add_mem (a d h) (b d (p.length_eq ▸ h))
theorem mem_span_bounded_words_of_pow [Fintype κ] {e : ℕ} (scale2 : ∀ i, x i ^ (e + 1) ∈ wordFiltration x R e) {a : A} (h : a ∈ Algebra.adjoin R (Set.range x)) :
    a ∈ span R (Set.range fun f : Fin (Fintype.card κ * e) → Option κ => (List.ofFn fun j => (f j).elim 1 x).prod) := by
  classical
  have k : ∀ d, wordFiltration x R d ≤ wordFiltration x R (Fintype.card κ * e) := fun d => by
    induction d with
    | zero => exact wordSpan_mono (Nat.zero_le _)
    | succ d ih =>
      refine span_le.2 ?_
      rintro _ ⟨l, hl, rfl⟩
      by_cases c : ∀ i, l.count i ≤ e
      · refine list_prod_mem_wordFiltration l ?_
        rw [← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := Finset.univ) fun _ _ => Finset.mem_univ _]
        simpa using Finset.sum_le_card_nsmul Finset.univ _ e fun i _ => c i
      push Not at c
      obtain ⟨i, c⟩ := c
      obtain ⟨l', p⟩ := (List.replicate_sublist_iff.2 (Nat.succ_le_of_lt c)).exists_perm_append
      have := p.length_eq
      refine ih ((sub_mem_iff_left _ ?_).1 (perm_prod_sub_mem_lower monoElt p d hl))
      rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
      exact wordSpan_mono (by simp at this; omega) (mul_mem_wordFiltration (scale2 i) (list_prod_mem_wordFiltration l' le_rfl))
  have g : ∀ d, wordFiltration x R d ≤ span R (Set.range fun f : Fin d → Option κ => (List.ofFn fun j => (f j).elim 1 x).prod) :=
    fun d => span_mono (by
      induction d with
      | zero => rintro _ ⟨l, a, rfl⟩; exact ⟨nofun, by simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 a)]⟩
      | succ d ih =>
        rintro _ ⟨_ | ⟨i, l⟩, a, rfl⟩
        · exact ⟨fun _ => none, by simp⟩
        · obtain ⟨f, e⟩ := ih ⟨l, Nat.le_of_succ_le_succ a, rfl⟩
          exact ⟨Fin.cons (some i) f, by simp [List.ofFn_succ, ← e]⟩)
  refine g _ ?_
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact k _ (mem_wordFiltration_one i)
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact smul_mem _ _ (list_prod_mem_wordFiltration [] (Nat.zero_le _))
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact k _ (mul_mem_wordFiltration a b)
end

theorem dual_apply_sum_mul_eval (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {κ : Type} [Fintype κ]
    {W W' : Submodule ℂ (κ → ℂ)} (h : ∀ σ : ℂ ≃+* ℂ, ∀ w ∈ W, σ ∘ w ∈ W)
    (h' : ∀ q : κ → ℚ, (fun i => (q i : ℂ)) ∈ W → (fun i => (q i : ℂ)) ∈ W') : W ≤ W' := by
  classical
  suffices H : ∀ s : Finset κ, ∀ w ∈ W, (∀ i ∉ s, w i = 0) → w ∈ W' from fun w a => H Finset.univ w a (by simp)
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
  intro w a z
  have ih' : ∀ j, ∀ v ∈ W, (∀ i ∉ s, v i = 0) → j ∈ s → v j = 0 → v ∈ W' := fun j v b c d e =>
    ih _ (Finset.erase_ssubset d) v b fun i n => by
      by_cases o : i = j
      exacts [o ▸ e, c i fun p => n (Finset.mem_erase.2 ⟨o, p⟩)]
  by_cases o : w = 0
  · exact o ▸ zero_mem _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 o
  replace hi : w i ≠ 0 := hi
  rw [← smul_mem_iff _ (inv_ne_zero hi)]
  have a' := W.smul_mem (w i)⁻¹ a
  have z' : ∀ j ∉ s, ((w i)⁻¹ • w) j = 0 := fun j n => by simp [z j n]
  have hNormalized : ((w i)⁻¹ • w) i = 1 := inv_mul_cancel₀ hi
  have is : i ∈ s := by_contra fun n => hi (z i n)
  generalize (w i)⁻¹ • w = v at a' z' hNormalized
  by_cases f : ∀ j (σ : ℂ ≃+* ℂ), σ (v j) = v j
  · choose q e using fun j => fx _ (f j)
    obtain rfl := funext e
    exact h' q a'
  push Not at f
  obtain ⟨j, σ, n⟩ := f
  have d := sub_mem (h σ v a') a'
  have d0 : ∀ j ∉ s, (σ ∘ v - v) j = 0 := fun j n => by simp [z' j n]
  have hSubNeZero : (σ ∘ v - v) j ≠ 0 := sub_ne_zero.2 n
  have d1 := ih' i _ d d0 is (by simp [hNormalized])
  generalize σ ∘ v - v = u at d d0 hSubNeZero d1
  refine (sub_mem_iff_left _ (W'.smul_mem (v j / u j) d1)).1 (ih' j _ (sub_mem a' (W.smul_mem _ d)) (fun l n => ?_)
    (by_contra fun n => hSubNeZero (d0 j n)) ?_)
  · simp [z' l n, d0 l n]
  · simp [hSubNeZero]

end PureShimura2.HasPermutationExpansion
