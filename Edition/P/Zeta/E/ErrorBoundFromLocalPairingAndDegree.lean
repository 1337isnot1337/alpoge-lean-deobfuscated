/- Reading edition
Combines a local pairing lower bound at zero, a fiber Gram upper bound and a degree
inequality to bound an error term. The name `exists_divisible_bounded_polynomial` is a
real variable, not an existence statement or a polynomial. The name
`third_joint_of_generation_and_bounds` is the degree inequality. The name `errorBound4`
carries a suffix with no meaning here.
-/

module
public import P.ZeroEstimates.L.LocalPairingVersusGenericFiber

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field.LowerBound

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem error_le_of_pairing_gram_and_degree (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : FrobeniusProjectiveFiltration p M} (hfin : hb.HasFiniteDegree2)
    {D m o₁ o₂ θ errorBound4 exists_divisible_bounded_polynomial S : ℝ} (h0 : D + t * m - o₁ ≤ ProjectiveFiltration.localPairing ((0 : K) : OnePoint K) (t • F) hb + exists_divisible_bounded_polynomial)
    (hw : pairing2 (hb.eval2 w) F ≤ m + θ) (third_joint_of_generation_and_bounds : hb.degree4 + S ≤ D + o₂) (hS : errorBound4 ≤ S) :
    errorBound4 ≤ exists_divisible_bounded_polynomial + o₁ + o₂ + t * θ := by
  have h1 := localPairing_sub_degree_le_fiber_gram p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : pairing2 (hb.eval2 w) (t • F) = t * pairing2 (hb.eval2 w) F := inner_smul_right2 _ _ _
  have h3 : (t : ℝ) * pairing2 (hb.eval2 w) F ≤ t * (m + θ) := mul_le_mul_of_nonneg_left hw t.2
  nlinarith

end ZetaTheory.SmallDigitFold
