/- Reading edition
Identifies the weighted norm, comparison center and error with their upper half-plane
definitions to derive a product bound for equivariant holomorphic families.
-/

module
public import P.Consequences.C.CongruenceLiftsAndWeightedNormBoundsPart2
public import P.AdditionalResults.E.EquivariantWeightedNormComparison

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane

theorem weighted_norm_eq_upper_half_plane :
    ArithmeticResults.weightedNorm = UpperHalfPlane.weightedNorm :=
  rfl

theorem comparison_center_eq_upper_half_plane :
    ArithmeticResults.normComparisonCenter = UpperHalfPlane.normComparisonCenter :=
  rfl

theorem comparison_error_eq_upper_half_plane :
    ArithmeticResults.normComparisonError = UpperHalfPlane.normComparisonError :=
  rfl

theorem weighted_norm_product_bound : WeightedNormProductBound := by
  intro G _ _ red F k T M hF hbdd hk hT hM hequiv hCompat
  rw [weighted_norm_eq_upper_half_plane, comparison_center_eq_upper_half_plane,
    comparison_error_eq_upper_half_plane] at *
  exact exists_weighted_norm_product_bound red F hF hbdd hk hT hM hequiv hCompat

end ArithmeticResults
