import Notes.PrimeBlocks.Proof
import P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog
import Lean

open Finset AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition

namespace PrimeBlocks

universe u

example : (type_of% @oneBlock.{u}) = (type_of% @exists_subset_sum_between.{u}) := rfl

-- Project 11 · P.M58324 · lines 11–13 and 70–88
/-- Recover the archive's cardinality guarantee from the total-weight criterion. -/
theorem fromCount : type_of% @exists_disjoint_prime_blocks := by
  intro S prime T L hT hL cap m count
  apply primeBlocks S prime hT hL cap m
  have lower := card_nsmul_le_sum S (fun p => Real.log p) (1 / 2) fun p hp => by
    have : Real.log 2 ≤ Real.log p :=
      Real.log_le_log two_pos (by exact_mod_cast (prime p hp).two_le)
    linarith [Real.log_two_gt_d9]
  rw [nsmul_eq_mul] at lower
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The five-prime example satisfies the new budget but fails the old count. -/
theorem fivePrimes :
    let S : Finset ℕ := {2, 3, 5, 7, 11}
    (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, Real.log p ≤ Real.log 11) ∧
    2 * Real.log 30 ≤ ∑ p ∈ S, Real.log p ∧
    (S.card : ℝ) < 2 * (2 * Real.log 30 + 1) := by
  intro S
  have prime : ∀ p ∈ S, p.Prime := by decide
  refine ⟨prime, fun p hp => Real.log_le_log (by exact_mod_cast (prime p hp).pos) ?_, ?_, ?_⟩
  · have bound : ∀ p ∈ S, p ≤ 11 := by decide
    exact_mod_cast bound p hp
  · have weight : (∏ p ∈ S, p : ℕ) = 2310 := by decide
    have h : Real.log ((30 : ℝ) ^ 2) ≤ Real.log 2310 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    rw [← Real.log_prod fun p hp => by exact_mod_cast (prime p hp).ne_zero, ← Nat.cast_prod, weight]
    norm_num at h ⊢
    exact h
  · have size : S.card = 5 := by decide
    rw [size]
    have h : Real.log ((2 : ℝ) ^ 2) ≤ Real.log 30 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h ⊢
    linarith [Real.log_two_gt_d9]

/-- In particular we get two disjoint blocks with products in [30/11, 30]. -/
theorem twoBlocks :
    ∃ B : Fin 2 → Finset ℕ, (∀ i, B i ⊆ {2, 3, 5, 7, 11}) ∧
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, Real.log 30 - Real.log 11 ≤ Real.log (∏ p ∈ B i, p : ℕ) ∧
        Real.log (∏ p ∈ B i, p : ℕ) ≤ Real.log 30 := by
  obtain ⟨prime, cap, budget, _⟩ := fivePrimes
  exact primeBlocks _ prime (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
    cap 2 (by simpa using budget)

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let source := [``exists_subset_sum_between, ``exists_disjoint_prime_blocks]
  for name in source ++ [``oneBlock, ``pack, ``primeBlocks, ``fromCount, ``fivePrimes, ``twoBlocks] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, step) in [(``fromCount, ``primeBlocks), (``twoBlocks, ``primeBlocks),
      (``primeBlocks, ``pack), (``pack, ``oneBlock)] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    unless deps.contains step do throwError "Missing {step} in {name}"
    for orig in source do
      if deps.contains orig then throwError "{name} uses {orig}"

end PrimeBlocks
