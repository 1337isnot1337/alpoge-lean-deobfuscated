/- Reading edition
Derives a statement from the column-space orthonormal basis result and Weierstrass ℘
bounds by applying a combining lemma to previously proved components.
-/

import P.Consequences.I.IndependentSumsAssembly
import P.Consequences.S.SecondDerivativeLatticeSeries
import P.Consequences.S.SecondDerivSumUpperEstimate
import P.Consequences.R.RankCauchySchwarzFromSubfamily
import P.Consequences.I.IndependentFamilyCriterionProof
import P.Consequences.L.LineStabilizerFamilies
import P.Consequences.M.MatrixPencilSingletonFamilies
import P.Consequences.A.AffineLineSumLowerBound
import P.Consequences.B.BasisSingletonLowerEstimate
import P.Consequences.S.StabilizerIndependenceProof
import P.Consequences.P.PencilIndependenceProof

namespace ArithmeticResults.EllipticTorsionTheory

open SecondDerivSumIndependence

theorem column_basis_bound_assembly : IndependentSumsFromRankBound :=
  independent_sums_from_steps has_sum_six_div_sub_pow_four second_deriv_sum_upper_bound_holds
    rank_bound_step_holds independent_family_criterion_holds stabilizer_line_family_holds pencil_singleton_family_holds
    line_sum_lower_bound_holds basis_singleton_lower_bound_holds stabilizer_independence_holds pencil_independence_holds

end ArithmeticResults.EllipticTorsionTheory
