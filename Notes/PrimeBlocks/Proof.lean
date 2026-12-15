import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-! # Disjoint prime blocks from total weight -/

open Finset
namespace PrimeBlocks

-- Project 11 · P.M58324 · lines 45–54 · adapted
/-- A largest feasible subset cannot fall short by more than one item. -/
theorem oneBlock {α : Type*} [DecidableEq α] (f : α → ℝ) {T L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (S : Finset α)
    (cap : ∀ a ∈ S, f a ≤ L) (enough : T ≤ ∑ a ∈ S, f a) :
    ∃ B ⊆ S, T - L ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ T := by
  let feasible := S.powerset.filter fun B => ∑ a ∈ B, f a ≤ T
  have empty : ∅ ∈ feasible := by simp [feasible, hT]
  obtain ⟨B, hB, largest⟩ := feasible.exists_max_image Finset.card ⟨∅, empty⟩
  obtain ⟨sub, below⟩ := mem_filter.mp hB
  have inside := mem_powerset.mp sub
  refine ⟨B, inside, ?_, below⟩
  by_cases h : B = S
  · subst B
    linarith
  obtain ⟨a, ha, fresh⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨inside, h⟩)
  by_contra! short
  have extend : insert a B ∈ feasible := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha inside), ?_⟩
    rw [sum_insert fresh]
    linarith [cap a ha]
  have := largest _ extend
  rw [card_insert_of_notMem fresh] at this
  omega

/-- Give each block its own target. Only their sum needs to fit in S. -/
theorem pack {α : Type*} [DecidableEq α] (f : α → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (S : Finset α) (cap : ∀ a ∈ S, f a ≤ L) {m : ℕ} (T : Fin m → ℝ)
    (hT : ∀ i, 0 ≤ T i) (budget : ∑ i, T i ≤ ∑ a ∈ S, f a) :
    ∃ B : Fin m → Finset α, (∀ i, B i ⊆ S) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, T i - L ≤ ∑ a ∈ B i, f a ∧ ∑ a ∈ B i, f a ≤ T i := by
  induction m generalizing S with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at budget
    have tail : 0 ≤ ∑ i : Fin m, T i.succ := sum_nonneg fun _ _ => hT _
    obtain ⟨B, sub, bounds⟩ := oneBlock f (hT 0) hL S cap (by linarith)
    -- We spent at most T 0, so the remaining targets still fit.
    have rest : ∑ i : Fin m, T i.succ ≤ ∑ a ∈ S \ B, f a := by
      rw [← sum_sdiff sub] at budget
      linarith [bounds.2]
    obtain ⟨C, inside, apart, good⟩ := ih (S \ B) (fun a ha => cap a (sdiff_subset ha))
      (fun i => T i.succ) (fun _ => hT _) rest
    have separate : ∀ i, Disjoint B (C i) :=
      fun i => disjoint_sdiff.mono_right (inside i)
    refine ⟨Fin.cons B C, ?_, ?_, ?_⟩
    · exact (Fin.forall_fin_succ ..).mpr ⟨sub, fun i => (inside i).trans sdiff_subset⟩
    · exact pairwise_fin_succ_iff.mpr ⟨fun i => (separate i).symm, separate, apart⟩
    · exact (Fin.forall_fin_succ ..).mpr ⟨bounds, good⟩

-- Project 11 · P.M58324 · lines 70–88 · adapted
/-- The total log weight suffices, regardless of how many primes carry it. -/
theorem primeBlocks (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) {T L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (cap : ∀ p ∈ S, Real.log p ≤ L)
    (m : ℕ) (budget : m * T ≤ ∑ p ∈ S, Real.log p) :
    ∃ B : Fin m → Finset ℕ, (∀ i, B i ⊆ S) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, T - L ≤ Real.log (∏ p ∈ B i, p : ℕ) ∧ Real.log (∏ p ∈ B i, p : ℕ) ≤ T := by
  obtain ⟨B, sub, apart, good⟩ := pack (fun p : ℕ => Real.log p) hL S cap
    (fun _ : Fin m => T) (fun _ => hT) (by simpa using budget)
  refine ⟨B, sub, apart, fun i => ?_⟩
  rw [Nat.cast_prod, Real.log_prod fun p hp => by exact_mod_cast (prime p (sub i hp)).ne_zero]
  exact good i

end PrimeBlocks
