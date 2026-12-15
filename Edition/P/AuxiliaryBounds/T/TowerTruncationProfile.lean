/- Reading edition
Shows that truncating tower constants at their length and converting the result to a
bounded step function recovers the truncated difference profile at the top index K.
-/

module
public import P.AuxiliaryBounds.L.LevelDataCopySumsAndScales

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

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
