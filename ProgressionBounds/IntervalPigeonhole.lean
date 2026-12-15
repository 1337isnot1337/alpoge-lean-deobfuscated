module
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.Interval.Finset.Nat

public section

/-!
# A large set of points has a crowded fixed-width window

Give each point `i` the label `(i - a) / W` of its aligned block of width `W`.
If every label had at most `N - 1` points, the total could not exceed the
number of labels times `N - 1`. Pigeonhole directly supplies an overfull
fiber; the quotient bounds place it in one half-open window.

Source: Levent Alpöge, Anonymous and Claude, project-05, P.M10770,
lines 8–34 (`w180387`). The reversible reading is
`Edition/P/Consequences/I/IntervalPigeonholeWindow.lean`, lines 13–39
(`ArithmeticResults.exists_window_with_many`).
The source imports P.M18343, but the statement and argument need only Mathlib.
-/

namespace ProgressionBoundsTeaching

-- Project 05 · P.M10770 · lines 8–34 · w180387 · adapted
/-- A set exceeding the capacity of the aligned blocks has at least `N` points
in a window of width `W` starting at or to the right of `a`. -/
theorem existsWindowWithAtLeast {G : Finset ℕ} {a b W N : ℕ}
    (widthPositive : 0 < W) (withinInterval : G ⊆ Finset.Ico a b)
    (overCapacity : (N - 1) * ((b - a) / W + 1) < G.card) :
    ∃ j, a ≤ j ∧ N ≤ (G.filter (fun i => j ≤ i ∧ i < j + W)).card := by
  let blockLabel (i : ℕ) : ℕ := (i - a) / W
  let labels := Finset.range ((b - a) / W + 1)
  have labelInRange (i : ℕ) (point : i ∈ G) : blockLabel i ∈ labels := by
    have intervalBounds := Finset.mem_Ico.mp (withinInterval point)
    have offsetLe : i - a ≤ b - a := by omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right offsetLe))
  have exceedsCapacity : labels.card * (N - 1) < G.card := by
    change (Finset.range ((b - a) / W + 1)).card * (N - 1) < G.card
    rw [Finset.card_range, Nat.mul_comm]
    exact overCapacity
  obtain ⟨label, _, crowdedFiber⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := blockLabel) (s := G) (t := labels) labelInRange exceedsCapacity

  let start := a + W * label
  have fiberInWindow : (G.filter (fun i => blockLabel i = label)) ⊆
      G.filter (fun i => start ≤ i ∧ i < start + W) := by
    intro i inFiber
    obtain ⟨point, pointLabel⟩ := Finset.mem_filter.mp inFiber
    have leftEndpoint := (Finset.mem_Ico.mp (withinInterval point)).1
    change (i - a) / W = label at pointLabel
    have leftOffset : W * label ≤ i - a := by
      simpa only [pointLabel] using Nat.mul_div_le (i - a) W
    have rightOffset : i - a < W * label + W := by
      simpa only [pointLabel, Nat.mul_succ] using Nat.lt_mul_div_succ (i - a) widthPositive
    exact Finset.mem_filter.mpr ⟨point, by dsimp [start]; omega, by dsimp [start]; omega⟩

  have enoughInFiber : N ≤ (G.filter (fun i => blockLabel i = label)).card := by omega
  exact ⟨start, by dsimp [start]; omega, enoughInFiber.trans (Finset.card_le_card fiberInWindow)⟩

end ProgressionBoundsTeaching
