import RationalAbc.LocalEstimate.PathWeights
import RationalAbc.LocalEstimate.SourceBudget

/-!
# The source degree for one active label

P.M40186:68–98,184,226 uses one slot of length one. Its sole digit
contributes a unit in column zero of the false row. Consequently the
reference in P.M14276:62–64 is just κ times the size of this row.

Here we specialize the degree argument to that support. Apply
SizeWitness.lift_spec and bound its error by λ²J/t¹⁷ using
pre.num.degreeError. This gives the additive bound and the J^(5/4)
cap for any source of the same degree, as needed in Path.of_jets.
This does not identify the single lift with the full representative
of P.M97351:233–238, or prove a comparison for arbitrary tuple tests.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open Preliminary Preliminary.Selection Preliminary.Exchange
open LocalEstimate UniformTransfer WeightedCount.Support

variable {A : ArithmeticData} {T : RuleSystem} {S : SizeWitness A T.n}
  {l : T.ι} {s : WittCoordIdx T.dep → ℝ≥0} {J t : ℝ} {b C Q : ℕ}

theorem slot_reference (S : SizeWitness A T.n) (z : Label T.dep → ℝ)
    (hn : 0 < T.n) (hl : T.dep l = 1) (digit : WittCoordIdx T.dep)
    (slot : slotOf digit = l) (indicator : ∀ β, s β = if slotOf β = l then 1 else 0) :
    weightedReference S z (weights T.dep s 0) = S.κ * z (digit, false) := by
  let first : Fin T.n := ⟨0, hn⟩
  have zero : ∀ β : WittCoordIdx T.dep, slotOf β = l → depthOf β = 0 := by
    intro β h
    have lt : depthOf β < T.dep (slotOf β) := β.2
    rw [h, hl] at lt
    omega
  rw [weightedReference, Finset.sum_eq_single (digit, false)]
  · rw [weightedMoment, Finset.sum_eq_single first]
    · simp [weights, first, zero digit slot, indicator, slot]
    · intro j _ ne
      have nj : (j : ℕ) ≠ 0 := fun h => ne (Fin.ext h)
      simp [weights, zero digit slot, nj]
    · simp
  · rintro ⟨β, bit⟩ _ ne
    cases bit with
    | true => simp [weightedMoment, weights]
    | false =>
      have h : slotOf β ≠ l := by
        intro eq
        have same : β = digit :=
          Subtype.ext (Prod.ext (eq.trans slot.symm) ((zero β eq).trans (zero digit slot).symm))
        exact ne (by rw [same])
      simp [weightedMoment, weights, indicator, h]
  · simp

/-- Only equality with the degree of the single lift is required. -/
theorem slot_source_bounds (pre : Preconditions S b C J t Q)
    (z : Label T.dep → ℝ) (hz : ∀ i, z i ∈ S.sizes)
    (hl : T.dep l = 1) (digit : WittCoordIdx T.dep) (slot : slotOf digit = l)
    (indicator : ∀ β, s β = if slotOf β = l then 1 else 0)
    {source : A.Global}
    (moved : A.degree source = A.degree (S.lift (z (digit, false)) ⟨0, pre.positive⟩)) :
    A.degree source ≤ weightedReference S z (weights T.dep s 0) +
      (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J ∧ A.degree source ≤ J ^ (5 / 4 : ℝ) := by
  have one : (1 : ℝ) ≤ Q := by exact_mod_cast (by have := pre.large; omega : 1 ≤ Q)
  have ht : 1 ≤ t := (one_le_pow₀ one).trans pre.power
  have jp : 0 < J := by linarith [pre.scale.J_large]
  refine source_bounds pre z (weights T.dep s 0) hz ?_ ?_
  · rw [(slot_weights pre.positive hl digit slot indicator).1]
    exact one_le_pow₀ one
  rw [slot_reference S z pre.positive hl digit slot indicator, moved]
  let first : Fin T.n := ⟨0, pre.positive⟩
  have raw := (S.lift_spec _ (hz (digit, false)) first).2.2.1
  have extra : S.degreeError ≤ (S.lam : ℝ) ^ 2 * J / t ^ 13 :=
    pre.num.degreeError.2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ ht (by decide)))
  rw [pre.num.slopeLoss] at raw
  simpa only [first, Nat.cast_zero, zero_add, mul_one, mul_assoc] using
    raw.trans (add_le_add le_rfl extra)

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
