/- Reading edition
Assembles previously established component results to show that any orbit point structure
for odd primes extends to an orbit line structure, given limit, generation and completion
hypotheses.
-/

module

public import P.Zeta.O.OrbitLinesFromOrbitPoints
public import P.Zeta.T.TeichmullerExpansionProof
public import P.Zeta.Z.ZeroDistanceImpliesEqual
public import P.Zeta.S.ShiftCancellationProof
public import P.Zeta.O.OverClosedUnderLimitsProof
public import P.Zeta.T.TeichmullerDigitsGiveWordsProof
public import P.Zeta.O.OrbitPointCompatInvarianceProof
public import P.Zeta.O.OrbitLineBaseCaseProof
public import P.Zeta.L.LineLawGeneratorMoveProof
public import P.Zeta.L.LineLawTorusMoveProof
public import P.Zeta.S.SwapGeneratorFixesLineZeta
public import P.Zeta.S.SwapCommutesWithStabilizer
public import P.Zeta.S.SwapFixesTorusLimitProof
public import P.Zeta.P.PrimitiveClosureCriterionProof

@[expose] public section

namespace ZetaTheory.WittFrameConstruction
open WittCoordinates2 WittCoordinates2.ProjectiveLineIndex

theorem orbit_line_extension : OrbitLineExtension :=
  orbit_line_extension_of_line_laws exists_teichmuller_expansion_mod_pow eq_of_controlled_approx_zero origin_line_cancellation over_closed_under_limits word_approximation_away_from_origin_of_digits orbit_point_congr_of_word_approximation orbit_line_base_case line_law_generator_equivariance line_law_torus_limit
    swap_fixes_disjoint_integral_line swap_commutes_with_coordinate_stabilizer swap_fixed_torus_limit primitive_vector_induction_away_from_finset

end ZetaTheory.WittFrameConstruction
