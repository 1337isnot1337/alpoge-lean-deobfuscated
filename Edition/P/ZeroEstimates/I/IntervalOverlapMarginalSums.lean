/- Reading edition
Defines the nonnegative interval overlap length and proves its symmetry, telescoping
difference identity, vanishing for disjoint intervals, and marginal sum decompositions for
antitone sequences sharing an initial value and vanishing at a horizon.
-/

module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Order.IntervalOverlap

def overlap2 (x y s t : ℝ≥0) : ℝ≥0 := min y t - max x s

theorem overlap_comm (x y s t : ℝ≥0) : overlap2 x y s t = overlap2 s t x y := by
  simp only [overlap2, min_comm, max_comm]

theorem coe_overlap_eq_sub_of_le {x y s t : ℝ≥0} (hst : s ≤ t) :
    (overlap2 x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [overlap2, NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_max]
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem overlap_eq_zero_of_le {x y s t : ℝ≥0} (h : y ≤ s) : overlap2 x y s t = 0 := by
  unfold overlap2
  exact tsub_eq_zero_of_le ((min_le_left y t).trans (h.trans (le_max_right x s)))

theorem sum_range_overlap_right {u v : ℕ → ℝ≥0} (hu : Antitone u) (hWitness : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : v N = 0) (j : ℕ) :
    ∑ j' ∈ Finset.range N, overlap2 (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j' _ => coe_overlap_eq_sub_of_le (hWitness (Nat.le_succ j')),
    Finset.sum_range_sub' (fun k => ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

theorem sum_range_overlap_left {u v : ℕ → ℝ≥0} (hu : Antitone u) (hWitness : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : u N = 0) (j' : ℕ) :
    ∑ j ∈ Finset.range N, overlap2 (u (j + 1)) (u j) (v (j' + 1)) (v j') = v j' - v (j' + 1) := by
  simp only [overlap_comm (u _)]
  exact sum_range_overlap_right hWitness hu h0.symm hN j'

end ZeroEstimates.Cone.Order.IntervalOverlap
