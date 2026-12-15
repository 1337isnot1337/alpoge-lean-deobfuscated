/- Reading edition
Bundles as one proposition-valued structure the many auxiliary hypotheses, covering size
bounds, chart covers, uniform level conditions, finiteness estimates and gluing, used as
inputs elsewhere in the mixed Shimura development.
-/

import P.Shimura.I.IntegralChangeOfBasisStatements
import P.MixedShimura.S.SpecialLocusAndLocalCaseData

set_option autoImplicit false
namespace MixedShimura3
open PureShimura2
structure CoordPolynomial : Prop where
  (t2 : LinearGroup.hMulLe17) (hEstimate13 : LinearGroup.hBetaLe5) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (all_statements_of_orthogonal_to_both : LinearGroup.StepDescentProperty) (atlas : MixedShimura2.AnalyticUniformization.FiniteChartCover2) (en : MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition) (flow_dimension_from_factorization : G.zariskiLimit)
  (statement_of_large_index : MixedShimura2.Special2.UniformLevelExistenceCondition) (exists_small_admissible_lie : MixedShimura2.Special2.UniformFrobeniusCondition) (valuation_bound_of_height : MixedShimura2.Special2.ValuationDominationCountStatement) (eventual_height_le_epsilon_mul : Z.AuxiliaryHeightSublinear) (plus : Z.ExistsAdaptedTranscendenceBasis) (level2 : Z.uniformGeneralTypeBound) (is_galois_of_algebraic_alg_closed : Z.GaloisActionOnDomainPoints) (theta_congruence_up_to_sign : Z.thetaRigidity)
  (inertia_prime_dvd_discriminant : Z.InertiaImpliesRamifiedDiscriminant) (hCoordBound11 : ∀ S, H.uniformCoordinateSystemBound S) (hcLe2 : ∀ S, uniformKernelLevelBound S → torsionLevelFromThreeBounds S) (consequence_of_common_and_shared : FinitenessEstimates.BoundedInvariantProjector) (isActiveSlot : ∀ (S : Scheme2) D, H.PowerValuesCommuteWithCells (S.C D)) (fill : Siegel2.AlgebraicLocusFromLocalCharts)
end MixedShimura3
