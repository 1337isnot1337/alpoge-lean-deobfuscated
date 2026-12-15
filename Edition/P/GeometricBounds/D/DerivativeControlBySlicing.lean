/- Reading edition
Assembles almost everywhere nonvanishing slice discriminants, finiteness of slices and
degree preservation to deduce the frame derivation rigidity statement from the
substitution and chart hypotheses.
-/

import P.GeometricBounds.C.CoverSliceRestrictionProperties

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

open SliceProperties in
theorem slice_properties : RigidityFromZeroLocusAndCharts := fun hBase sh _ _ _ _ hU =>
  ⟨ae_slice_discriminant_ne_zero hBase hU, fun _ ha => ⟨slice_isFiniteCover sh hU ha, slice_indexWeight_eq sh hU ha, fun _ => holomorphic_slice sh hU ha,
    fun _ => regular_slice sh hU ha, fun _ => regular_weight_slice sh hU ha, alpha_le_slice_alpha, slice_alpha_le_alpha⟩⟩

end ArithmeticCore.MilnorWood2.ChartCover2
