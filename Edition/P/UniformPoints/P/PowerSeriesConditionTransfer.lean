/- Reading edition
Combines the base supplement, polynomial approximation properties, and a coefficient
transfer hypothesis to derive the required implication for subspaces.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.P.PowerSeriesOrderDimensionEstimate
import P.AdditionalResults.T.TranscendenceDegreeVanishingRelations
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.Construction24.C
open UniformBounds2 MvPowerSeries

theorem independence_transfer (left_supplement_of_base : UniformBounds2.AnalyticFrameCoordinates) (binomialMatrix : UniformBounds2.TaylorExpansionProperties) (transfer_coefficient_sum_vanishing : UniformBounds2.TaylorVanishingSymmetry) : UniformPoints2.C.RelativeGrowthOfPowerBounds := by
  intro k K _ _ _ _ hg n t D τ U T fg b cp E q hq i p
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans hq)
  have hz := hs.comp_equiv e.symm
  have hFinGenE := fg_of_finite_transcendence_basis (K := K) T.fg hz
  obtain ⟨D', f, -⟩ := (left_supplement_of_base k E hFinGenE (Fin q) _ hz).1
  obtain ⟨τ', T'⟩ := (binomialMatrix.1 k E hFinGenE (Fin q) _ D' f).1
  refine left_independent_input_proof τ' T'.const (fg.pow i) (fun m u c => (binomialMatrix.2 k E K T.fg hg q _ D' τ' U T' fg m u c).1) ?_
  rintro _ ⟨m, u, c, hu, rfl⟩ s0
  have hOrderEq : (filteredWindow τ' u c).order = (filteredWindow τ u fun i => algebraMap E K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (TranscendenceDescentArguments.order_ge_iff_lowOrderVanishing transfer_coefficient_sum_vanishing T T' u c).trans (TranscendenceDescentArguments.order_ge_iff_lowOrderVanishing transfer_coefficient_sum_vanishing T T u _).symm
  exact hOrderEq ▸ cp i p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (hOrderEq.trans (order_eq_top_iff.2 h)))
end UniformPoints2.Construction24.C
