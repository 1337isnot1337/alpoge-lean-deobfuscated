/- Reading edition
Derives canonical height, discriminant height, torsion order, torsion count, point count
and minimal model bounds from abc-type inequalities, with explicit constants built from
the abc constant sequence.
-/

module
public import P.Consequences.E.EllipticPointEstimateAssembly
public import P.Consequences.D.DirectCorollaryAssembly
public import P.Consequences.D.DuplicationMapHeightComparison
public import P.Consequences.D.DuplicationHeightComparison
public import P.Consequences.D.DuplicationIterateDeterminantUpperBound
public import P.Consequences.D.DuplicationIteratesAndHeightEstimates
public import P.Consequences.D.DiscriminantPrimeLogSumReduction
public import P.Consequences.N.NontorsionHeightFromLocalEstimates
public import P.Consequences.C.CountingPointsOfBoundedNaiveHeight
public import P.Consequences.S.SmallMultipleBoundFromHeights
public import P.Consequences.C.CanonicalHeightLowerBoundAssemblyPart2
public import P.Consequences.U.UniformTorsionOrderFromHeightBounds
public import P.Consequences.D.DiscriminantScalingTorsionBound
public import P.Consequences.T.TorsionCountByDuplicationCollisions
public import P.Consequences.C.CanonicalHeightPointCountCorollary
public import P.Consequences.D.DiscriminantTermHeightComparison
public import P.Consequences.S.ShortWeierstrassModelReduction
public import P.Consequences.C.CanonicalHeightLowerBoundTransfer
public import P.Consequences.C.ComputabilityOfAuxiliaryConstants
public import P.Consequences.R.RadicalPowerAtOneFiftieth

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem height_difference_statement : HeightDifferenceStatement :=
  derive_auxiliary_point_estimate dup_map_lower_bound canonical_naive_height_diff_bound

theorem height_lower_bound_statement : HeightLowerBoundStatement :=
  point_bound_of_height_count dup_map_lower_bound canonical_naive_height_diff_bound
    duplication_det_upper_bound_of_inputs height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound
    height_bound_of_local_estimates card_le_of_naive_height_le small_multiple_bound_of_heights
    canonical_height_lower_bound_assembly

theorem disc_height_lower_statement : DiscHeightLowerStatement :=
  fun K hK ↦ discr_bound_of_coefficient_bound _ (height_lower_bound_statement K hK)

theorem torsion_order_statement : TorsionOrderStatement :=
  reduced_bound_of_local_point_count dup_map_lower_bound canonical_naive_height_diff_bound
    duplication_det_upper_bound_of_inputs height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound
    card_le_of_naive_height_le uniform_torsion_order_bound torsion_order_bound_of_minimal

theorem torsion_card_statement : TorsionCardStatement :=
  fun K hK ↦ torsion_count_of_order_bound _ projective_x_duplication (torsion_order_statement K hK)

theorem point_count_statement : PointCountStatement := fun K c hK hc ↦
  point_count_bound_of_height_bounds c (heightDenominator K) (torsionCardConstant K) hc (height_lower_bound_statement K hK)
    height_difference_statement canonicalHeight_properties.2.2.1 canonicalHeight_properties.2.1
    (torsion_card_statement K hK)

theorem minimal_model_statement : MinimalModelStatement := fun K hK ↦
  canonical_height_lower_bound_minimal _ (height_lower_bound_statement K hK)
    (short_weierstrass_reduction_bound minimal_model_common_scale_bound exists_rational_point_equiv_affine_x)
    canonicalHeight_properties affine_log_height_difference_bounded

theorem canonical_height_lower_of_abc (K : ℕ → ℕ) (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    CanonicalHeightLowerBound (heightConstant (szpiroConstant K 1)) :=
  height_lower_bound_statement _ (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK))

theorem disc_height_lower_of_abc (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    DiscriminantHeightLowerBound (discHeightConstant (szpiroConstant K 1)) :=
  disc_height_lower_statement _ (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK))

theorem torsion_order_of_abc (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    TorsionOrderBound (torsionOrderConstant (szpiroConstant K 1)) :=
  torsion_order_statement _ (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK))

theorem torsion_card_of_abc (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    TorsionCardBound (torsionCardConstant (szpiroConstant K 1)) :=
  torsion_card_statement _ (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK))

theorem point_count_of_abc (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : IntegralPointHeightBound c) :
    GroupPointCountBound (pointCountConstant (szpiroConstant K 1) c) :=
  point_count_statement _ c (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK)) hc

theorem minimal_model_height_of_abc (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    MinimalModelHeightLowerBound (minimalModelConstant (szpiroConstant K 1)) :=
  minimal_model_statement _ (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK))

end ArithmeticResults
