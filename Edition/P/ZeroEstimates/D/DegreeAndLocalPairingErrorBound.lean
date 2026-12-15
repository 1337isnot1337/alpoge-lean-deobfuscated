/- Reading edition
Combines a lower bound for the local pairing at zero with degree and generic fiber
estimates to bound an error term by explicit tolerances.
-/

module
public import P.ZeroEstimates.L.LocalPairingVersusGenericFiber

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem error_le_of_degree_and_localPairing (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : FrobeniusProjectiveFiltration p M} (hfin : hb.HasFiniteDegree2)
    {D o o' errorBound4 exists_divisible_bounded_polynomial S : ℝ} (h0 : D - o ≤ ProjectiveFiltration.localPairing ((0 : K) : OnePoint K) (t • F) hb + exists_divisible_bounded_polynomial)
    (hw : pairing2 (hb.eval2 w) F ≤ o') (third_joint_of_generation_and_bounds : hb.degree4 + S ≤ D + o) (hS : errorBound4 ≤ S) :
    errorBound4 ≤ exists_divisible_bounded_polynomial + 2 * o + t * o' := by
  have h1 := localPairing_sub_degree_le_fiber_gram p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : pairing2 (hb.eval2 w) (t • F) = t * pairing2 (hb.eval2 w) F := inner_smul_right2 _ _ _
  have h3 : (t : ℝ) * pairing2 (hb.eval2 w) F ≤ t * o' := mul_le_mul_of_nonneg_left hw t.2
  linarith

end ZeroEstimates.Field.LowerBound
