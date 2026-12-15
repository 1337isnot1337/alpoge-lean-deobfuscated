/- Reading edition
Defines an excess potential from scale, gap, and tau sequences, and shows it is
nonincreasing and nonnegative under suitable domination and vanishing hypotheses.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates.Cone.PiecewiseExcess

noncomputable def excessPotential (n : ℕ) (ε : ℝ) (S g τ : ℕ → ℝ) (j : ℕ) : ℝ :=
  (S j - g j) / 2 - ε * τ j - ∑ m ∈ (Finset.range n).filter (j < ·), τ m

theorem sum_filter_gt_succ (n : ℕ) (τ : ℕ → ℝ) (hτ : ∀ j, n ≤ j → τ j = 0) (j : ℕ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), τ m =
      τ (j + 1) + ∑ m ∈ (Finset.range n).filter (j + 1 < ·), τ m := by
  rw [Finset.sum_filter, Finset.sum_filter]
  by_cases hj : j + 1 < n
  · have hmem : j + 1 ∈ Finset.range n := Finset.mem_range.2 hj
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    simp only [lt_add_iff_pos_right, Nat.lt_one_iff, if_true, lt_self_iff_false, if_false, zero_add,
      Nat.lt_succ_self]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≠ j + 1 := Finset.ne_of_mem_erase hm
    by_cases h : j < m
    · have : j + 1 < m := by omega
      simp [h, this]
    · have : ¬ j + 1 < m := by omega
      simp [h, this]
  · rw [hτ (j + 1) (by omega), zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have h1 : ¬ j < m := by omega
    have h2 : ¬ j + 1 < m := by omega
    simp [h1, h2]

theorem excessPotential_antitone_nonneg2 (n : ℕ) {ε : ℝ} (S D g τ : ℕ → ℝ) (hTauEq8 : ∀ j, (1 - 2 * ε) * τ j = g j)
    (hTauLower : ∀ j, 0 ≤ τ j) (hTauLe17 : ∀ j, τ j ≤ D j) (hDGap : ∀ j, D j + D (j + 1) ≤ S j - S (j + 1))
    (hz : ∀ j, n ≤ j → S j = 0 ∧ g j = 0 ∧ τ j = 0) (j : ℕ) :
    excessPotential n ε S g τ (j + 1) ≤ excessPotential n ε S g τ j ∧ 0 ≤ excessPotential n ε S g τ j := by
  have hTauZeroFromN : ∀ j, n ≤ j → τ j = 0 := fun j hj => (hz j hj).2.2
  have hmono : ∀ j, excessPotential n ε S g τ (j + 1) ≤ excessPotential n ε S g τ j := by
    intro j
    unfold excessPotential
    rw [sum_filter_gt_succ n τ hTauZeroFromN j]
    have h1 := hTauEq8 j
    have h2 := hTauEq8 (j + 1)
    have h3 := hTauLe17 j
    have h4 := hTauLe17 (j + 1)
    have h5 := hDGap j
    nlinarith
  have hbase : ∀ j, n ≤ j → excessPotential n ε S g τ j = 0 := by
    intro j hj
    unfold excessPotential
    obtain ⟨hS, hg, ht⟩ := hz j hj
    have : (Finset.range n).filter (j < ·) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hm
      omega
    rw [this, Finset.sum_empty, hS, hg, ht]
    ring
  have hnn : ∀ k j, n ≤ j + k → 0 ≤ excessPotential n ε S g τ j := by
    intro k
    induction k with
    | zero => intro j hj; rw [hbase j (by omega)]
    | succ k ih =>
      intro j hj
      exact le_trans (ih (j + 1) (by omega)) (hmono j)
  exact ⟨hmono j, hnn n j (by omega)⟩

end ZeroEstimates.Cone.PiecewiseExcess
