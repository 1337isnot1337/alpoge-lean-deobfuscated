import RationalAbc.LocalEstimate.CongruencePath

/-!
# One depth-one slot gives interlaced weights

Project 11, P.M40186:68–87. Let s indicate a slot of length one
and assume 0 < T.n. Its only digit has depth zero. The false row
of that digit has weight one at index 0 in Fin T.n. Every other
entry vanishes, so both rows have zero tails starting at j ≥ 1.
-/

noncomputable section
open scoped NNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open Preliminary Preliminary.Selection LocalEstimate UniformTransfer WeightedCount.Support

theorem slot_weights {T : RuleSystem} {l : T.ι} {s : WittCoordIdx T.dep → ℝ≥0}
    (hn : 0 < T.n) (hl : T.dep l = 1) (digit : WittCoordIdx T.dep)
    (slot : slotOf digit = l) (indicator : ∀ β, s β = if slotOf β = l then 1 else 0) :
    let a := weights (n := T.n) T.dep s 0
    (∑ i, (a i : ℝ)) = 1 ∧
      interlaced (fun j => a ((digit, false), j)) (fun j => a ((digit, true), j)) := by
  intro a
  let first : Fin T.n := ⟨0, hn⟩
  have zero : ∀ β : WittCoordIdx T.dep, slotOf β = l → depthOf β = 0 := by
    intro β h
    have lt : depthOf β < T.dep (slotOf β) := β.2
    rw [h, hl] at lt
    omega
  have only : ∀ β : WittCoordIdx T.dep, slotOf β = l → β = digit := by
    intro β h
    exact Subtype.ext (Prod.ext (h.trans slot.symm) ((zero β h).trans (zero digit slot).symm))
  have row (j : Fin T.n) : a ((digit, false), j) = if j = first then 1 else 0 := by
    simp [a, weights, indicator, slot, zero digit slot, Fin.ext_iff, first]
  constructor
  · rw [Finset.sum_eq_single ((digit, false), first)]
    · simp [row]
    · rintro ⟨⟨β, b⟩, j⟩ _ ne
      cases b with
      | true => simp [a, weights]
      | false =>
        by_cases h : slotOf β = l
        · have eq := only β h
          subst β
          have diff : j ≠ first := fun hj => ne (by rw [hj])
          simp [row, diff]
        · simp [a, weights, indicator, h]
    · simp
  · intro r
    have left (i : ℕ) : tailWeight (fun j => a ((digit, false), j)) i =
        if i = 0 then 1 else 0 := by
      unfold tailWeight
      rw [Finset.sum_eq_single first]
      · simp [row, first]
      · intro j _ h
        simp [row, h]
      · simp
    have right : tailWeight (fun j => a ((digit, true), j)) r = 0 := by
      simp [tailWeight, a, weights]
    rw [left, right, left]
    by_cases h : r = 0 <;> simp [h]

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
