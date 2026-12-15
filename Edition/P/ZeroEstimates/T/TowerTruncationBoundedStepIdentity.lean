/- Reading edition
Proves by extensional unfolding that converting a tower profile truncated at its full
height into a bounded step function agrees with its truncated difference profile at the
top grid index.
-/

module
public import P.ZeroEstimates.A.AdmissibleScaleHypotheses

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem TowerConstants2.trunc_toBoundedStep_eq_profile {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) : (t.trunc t.n).toBoundedStep = t.truncatedDifferenceProfile g.K := by
  funext m μ
  simp only [RectangleRepresentation.toBoundedStep, TowerConstants2.trunc, TowerConstants2.truncatedDifferenceProfile, TowerConstants2.tensorPowBinomTerm, TowerConstants2.n, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_left (t.anti (Nat.zero_le i)), min_eq_left (t.anti (Nat.zero_le (i + L)))]
  by_cases h : m < t.hConstants2 i - t.hConstants2 (i + L) <;> simp [h]

end ZeroEstimates
