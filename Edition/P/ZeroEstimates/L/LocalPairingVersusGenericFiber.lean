/- Reading edition
Bounds a local pairing minus the finite degree of a projective filtration by the Gram
pairing with its generic fiber at any chosen point.
-/

module
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem localPairing_sub_degree_le_fiber_gram (s w : OnePoint K) (z : M.F) {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) :
    ProjectiveFiltration.localPairing s z ξ - ξ.degree4 ≤ pairing2 (ξ.eval2 w) z := by
  obtain ⟨b, hb⟩ : ∃ b : OnePoint K, b ≠ s := exists_ne s
  have h := local_pairing_pair_sub_degree_le_gram p hb.symm z 0 hξ
  rw [ProjectiveFiltration.local_pairing_zero_left, MetricCone.box_zero] at h
  have h2 := ProjectiveFiltration.gram_le_gram_genericFiber ξ (ProjectiveFiltration.constantLift _ z) w
  rw [ProjectiveFiltration.genericFiber_constantLift] at h2
  linarith

end ZeroEstimates.Field.LowerBound
