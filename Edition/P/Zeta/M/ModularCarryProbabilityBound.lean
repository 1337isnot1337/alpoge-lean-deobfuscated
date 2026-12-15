/- Reading edition
Shows that adding a value below Q to a uniform residue modulo Q2 causes a carry with
probability at most Q/Q2.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.D.DigitShiftBijectionAndProbabilities
public import P.ZeroEstimates.C.ConeShiftInvarianceAndReductionError

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.CarryProbability

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem prob_add_val_carry_le {Q Q₂ : ℕ} [NeZero Q₂] {B₂ : SampleDomain → ZMod Q₂} (hB : Uniform2 B₂) {V : SampleDomain → ℕ}
    (hV : ∀ o, V o < Q) :
    prob (fun o => (((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) ≤ (Q : ℝ) / Q₂ := by
  classical
  have himp : ∀ o, ((((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) →
      Q₂ ≤ (B₂ o).val + Q := by
    intro o h
    by_contra hlt
    push_neg at hlt
    have hVLtQ : V o < Q₂ := by have := hV o; omega
    have hValNatCast : ((V o : ℕ) : ZMod Q₂).val = V o := ZMod.val_natCast_of_lt hVLtQ
    have hsum : (B₂ o).val + ((V o : ℕ) : ZMod Q₂).val < Q₂ := by rw [hValNatCast]; have := hV o; omega
    apply h
    rw [ZMod.val_add_of_lt hsum, hValNatCast]
    push_cast
    ring
  refine le_trans (ZeroEstimates.probability_mono himp) ?_
  have hc := ZeroEstimates.PairConstruction.prob_le_card_div_of_uniform hB (fun b : ZMod Q₂ => Q₂ ≤ b.val + Q) Q (by
    intro _
    calc (Finset.univ.filter fun b : ZMod Q₂ => Q₂ ≤ b.val + Q).card
        ≤ (Finset.Ico (Q₂ - Q) Q₂).card := by
          refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_) (fun b _ b' _ h => ZMod.val_injective Q₂ h)
          have hb' := (Finset.mem_filter.1 hb).2
          have hlt := ZMod.val_lt b
          simp only [Finset.coe_Ico, Set.mem_Ico]
          omega
      _ = Q₂ - (Q₂ - Q) := Nat.card_Ico _ _
      _ ≤ Q := by omega)
  rwa [ZMod.card] at hc

end ZetaTheory.SelectedCoordinatePairs.CarryProbability
