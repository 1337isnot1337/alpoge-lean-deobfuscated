/- Reading edition
Shows that the top and negated parts of a signed digit expansion are opposite filtrations
and that step cancellation is preserved under sums and positive scalings.
-/

module
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem top_neg_isOpposite (B : SignedDigitExpansion) : Filtration2.IsOpposite (B.top h.W) (B.neg2 h.W) :=
  SignedDigitExpansion.of_equiv2 (W := h.W) B

theorem cancelsOnSteps_of_on2 (B : SignedDigitExpansion) {y : h.W.M.F} (hy : B.On2 y) : Filtration2.CancelsOnSteps (B.top h.W) (B.neg2 h.W) y := by
  haveI := h.toExt.isDense
  exact ((top_neg_isOpposite h B).compatible_iff_params_ok).2 (DigitPartitions.orthogonal_top_neg (W := h.W) hy)

theorem orthogonality_of_coordinate_separation2 (B : SignedDigitExpansion) {y : h.W.M.F} (hy : InFixedPolar y) (hoff : B.IsAdapted h.W y) :
    Filtration2.CancelsOnSteps (B.top h.W) (B.neg2 h.W) y ∧ pairing2 (B.top h.W) y = 0 ∧ pairing2 (B.neg2 h.W) y = 0 := by
  haveI := h.toExt.isDense
  exact cancellation_and_gram_of_adapted (top_neg_isOpposite h B) ⟨(SignedDigitExpansion.outputNode (W := h.W) B).1, (SignedDigitExpansion.on_top (W := h.W) B).1⟩
    ⟨(SignedDigitExpansion.outputNode (W := h.W) B).2, (SignedDigitExpansion.on_top (W := h.W) B).2⟩ hoff

theorem cancelsOnSteps_add (B : SignedDigitExpansion) {y y' : h.W.M.F} (hy : Filtration2.CancelsOnSteps (B.top h.W) (B.neg2 h.W) y)
    (hy' : Filtration2.CancelsOnSteps (B.top h.W) (B.neg2 h.W) y') : Filtration2.CancelsOnSteps (B.top h.W) (B.neg2 h.W) (y ⊞₂ y') :=
  (top_neg_isOpposite h B).compatible_box hy hy'

theorem smul_isOpposite_cancels (B : SignedDigitExpansion) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : Filtration2.CancelsOnSteps (B.top h.W) (B.neg2 h.W) y) :
    Filtration2.IsOpposite (c • B.top h.W) (c • B.neg2 h.W) ∧ Filtration2.CancelsOnSteps (c • B.top h.W) (c • B.neg2 h.W) y :=
  ⟨(top_neg_isOpposite h B).smul c, (top_neg_isOpposite h B).compatible_smul_pair hy c⟩

end ZeroEstimates.Field.Quantitative2.LowerBound
