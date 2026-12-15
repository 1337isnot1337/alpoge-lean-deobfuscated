import P.Roth.S.SkolemProblemSpecifications

/-!
# Remove a trailing zero coefficient without changing the recurrence tail

The state convention is a window of consecutive terms. The last coefficient
multiplies the oldest term, since the dot product uses `Fin.rev`. If that
coefficient is zero, discarding the oldest state entry and dropping the last
coefficient commute with one state update. Semiconjugacy lifts that identity
to every iterate. At positive reduced order, the first update of the larger
state moves its second entry into the first position, so the shorter
sequence agrees with the larger one **after one term**, not at index zero.

The drop from order one to order zero is separate: the shorter sequence is
defined to be identically zero, and the sole coefficient of the longer
sequence vanishes.

Source · project-03 · P.M49425, [archive lines 8–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M49425.lean#L8-L48).
This adapts all three proofs with their original types. The reversible reading
is `Edition/P/Roth/R/RecurrenceLastCoefficientZero.lean`.
-/

namespace SkolemZeroTeaching

open ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M49425 · lines 8–19 · adapted
private theorem suffixEntryAfterStep (order : ℕ) (coefficients state : Fin (order + 1) → ℤ)
    (lastZero : coefficients (Fin.last order) = 0) (slot : Fin order) :
    reverseStateRecurrenceStep (order + 1) coefficients state slot.succ =
      reverseStateRecurrenceStep order (fun i => coefficients i.castSucc)
        (fun i => state i.succ) slot := by
  have sameShiftBranch : slot.succ.val + 1 < order + 1 ↔ slot.val + 1 < order := by
    simp only [Fin.val_succ]
    omega
  unfold reverseStateRecurrenceStep
  by_cases stillInWindow : slot.val + 1 < order
  · -- Both updates simply read the next entry of their state windows.
    rw [dite_eq_left (sameShiftBranch.mpr stillInWindow), dite_eq_left stillInWindow]
    congr 1
  · -- Split off the zero last coefficient in the appended dot product.
    have longWindowEnds : ¬ slot.succ.val + 1 < order + 1 :=
      fun shifts => stillInWindow (sameShiftBranch.mp shifts)
    rw [dite_eq_right longWindowEnds, dite_eq_right stillInWindow, Fin.sum_univ_castSucc,
      lastZero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun coefficientIndex _ => ?_
    -- Reversal after keeping a coefficient corresponds to skipping an old entry.
    rw [Fin.rev_castSucc]

-- Project 03 · P.M49425 · lines 21–32 · adapted
private theorem suffixEntryAfterIterating (order : ℕ) (coefficients initial : Fin (order + 1) → ℤ)
    (lastZero : coefficients (Fin.last order) = 0) (steps : ℕ) (slot : Fin order) :
    (reverseStateRecurrenceStep (order + 1) coefficients)^[steps] initial slot.succ =
      (reverseStateRecurrenceStep order (fun i => coefficients i.castSucc))^[steps]
        (fun i => initial i.succ) slot := by
  let discardOldest : (Fin (order + 1) → ℤ) → (Fin order → ℤ) :=
    fun window i => window i.succ
  let shorterCoefficients : Fin order → ℤ := fun i => coefficients i.castSucc
  -- The one-step identity is an equality of states, not just of one output term.
  have stepsCommute : Function.Semiconj discardOldest
      (reverseStateRecurrenceStep (order + 1) coefficients)
      (reverseStateRecurrenceStep order shorterCoefficients) := by
    intro window
    funext j
    exact suffixEntryAfterStep order coefficients window lastZero j
  have iteratesCommute := (stepsCommute.iterate_right steps) initial
  exact congrArg (fun window : Fin order → ℤ => window slot) iteratesCommute

-- Project 03 · P.M49425 · lines 34–48 · adapted
/-- Dropping the zero trailing coefficient gives the one-term-shifted sequence. -/
theorem shiftAfterDroppingZeroLastCoefficient : RecSeqTrailingZeroShiftSpec := by
  intro order coefficients initial lastZero index
  cases order with
  | zero =>
    -- The longer sequence is at its first or a later update. Its update is zero.
    have onlyCoefficientZero : coefficients 0 = 0 := lastZero
    simp [reverseStateRecurrenceTerm, Function.iterate_succ_apply', reverseStateRecurrenceStep,
      onlyCoefficientZero]
  | succ order =>
    have shortPositive : 0 < order + 1 := Nat.succ_pos _
    have longPositive : 0 < order + 1 + 1 := Nat.succ_pos _
    have firstSlotReadsSecond (window : Fin (order + 1 + 1) → ℤ) :
        reverseStateRecurrenceStep (order + 1 + 1) coefficients window ⟨0, longPositive⟩ =
          window (Fin.succ ⟨0, shortPositive⟩) := by
      have shifts : 0 + 1 < order + 1 + 1 := by omega
      unfold reverseStateRecurrenceStep
      rw [dite_eq_left shifts]
      rfl
    -- Peel off the longer sequence's extra update, then compare the suffix.
    rw [reverseStateRecurrenceTerm, reverseStateRecurrenceTerm, dite_eq_left longPositive,
      dite_eq_left shortPositive, Function.iterate_succ_apply', firstSlotReadsSecond]
    exact suffixEntryAfterIterating (order + 1) coefficients initial lastZero index
      ⟨0, shortPositive⟩

end SkolemZeroTeaching
