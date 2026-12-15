/- Reading edition
Shows that reduction preserves cancellation of opposite pairs, the pairing with a reduced
element, and additivity, provided the reduced pair remains opposite.
-/

module
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.Auxiliary.F.FiltrationPairingAndOpposites

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OppositeReduction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (p : Place2 L)

theorem reduce_preserves_cancel_gram_box {u u' y : h.W.M.F} (hu : InAdaptedPathRange h u) (hu' : InAdaptedPathRange h u')
    (hTopNegCompatible : Filtration2.IsOpposite u u') (h0 : u ⊞₂ u' = 0) (hk : Filtration2.CancelsOnSteps u u' y)
    (hr : Filtration2.IsOpposite (h.restrictValue p u) (h.restrictValue p u')) :
    Filtration2.CancelsOnSteps (h.restrictValue p u) (h.restrictValue p u') (h.restrictValue p y) ∧ pairing2 (h.restrictValue p y) (h.restrictValue p u) = pairing2 y u ∧
      h.restrictValue p (y ⊞₂ u) = h.restrictValue p y ⊞₂ h.restrictValue p u := by
  have key : ∀ a b : h.W.M.F, pairing2 a b ≤ pairing2 (h.restrictValue p a) (h.restrictValue p b) :=
    fun a b => (Filtration2.inner_le_map_and_norm_map _ (fun S => (h.res p).dim_red S) (h.res p).red_top a b).1
  have hYOfK := (hTopNegCompatible.compatible_iff_inner_add_eq_zero y).1 hk
  have hle := hr.inner_add_inner_nonpos (h.restrictValue p y)
  have h1 := key y u
  have h2 := key y u'
  have hip : pairing2 (h.restrictValue p y) (h.restrictValue p u) = pairing2 y u := by linarith
  refine ⟨(hr.compatible_iff_inner_add_eq_zero _).2 (by linarith), hip, ?_⟩
  exact Filtration2.map_box_of_inner_eq _ (fun S => (h.res p).dim_red S) (h.res p).red_top y u hip

end ZeroEstimates.Field.Quantitative2.LowerBound.OppositeReduction
