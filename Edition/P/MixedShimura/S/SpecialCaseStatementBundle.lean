/- Reading edition
Combines many auxiliary hypotheses about frames, reductions, bounds and integrality to
establish simultaneously a list of intermediate statements used in the special-subvariety
case of the argument.
-/

import P.MixedShimura.L.LevelDivisibilityForOrbitTensors
import P.MixedShimura.U.UnipotentLevelBound
import P.MixedShimura.S.ScaledPairSpanAndSplitGadgets
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem preliminary_hypotheses (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (red : AdaptedPolynomialBasis) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement)
    (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (auxInput6 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (extInput : WeaklySpecialLatticeStatement) (hRegular18 : ProductCompatibilityStatement) (exists_uniform_linear_system_bound : IntegerSolutionBoundStatement) (ms : weightSpan) (bounded_lie_generators_holds : BoundedLieGeneratorsStatement) (estimates_of_tangent_lift : SquareMatrix3) :
    UnipotentGeneratedTorusAction ∧ GraphDifferenceInComplexification ∧ PairedSegmentOutputStatement ∧ UnipotentLevelBoundStatement ∧ CountingCurveAssembly ∧ SmallSubSpecialStatement ∧ PointedDifferentialAlgebra.SplitOrbitInclusion ∧ MainReduction3.SelfNormalizingFrameStatement :=
  have F : Frame2 := ⟨l1, routing_lower_bound, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData, hPullCompat, auxInput6, extInput, hRegular18⟩
  ⟨exists_conjugate_beta_of_frame F, biquadratic_eval_difference_bounds F, uniform_orbit_bound_holds F estimates_of_tangent_lift, unipotent_level_bound_holds F locUnif overflow_le_bucket_capacity energyBounds red hAdmissible42 ms bounded_lie_generators_holds exists_uniform_linear_system_bound, statement_of_frame F exists_singleton_norm_lower_bound, small_sub_special_holds F locUnif hAdmissible42, split_orbit_inclusion F locUnif, statement_of_frame_bot F⟩

end MixedShimura2.Special2.G
