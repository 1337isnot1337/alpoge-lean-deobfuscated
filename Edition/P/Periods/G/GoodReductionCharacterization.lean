/- Reading edition
Proves that good reduction of an abelian variety at a place is equivalent to an auxiliary
model criterion, constructing a proper flat group model in one direction.
-/

import P.Periods.G.GoodReductionModelCriterion
import P.Periods.L.LocalChartEstimatesAndThetaEvaluation
import P.Periods.G.GoodReductionFromLocalGroupLaw
import P.Periods.D.DescentOfLocalGroupLawEstimates
import P.Periods.G.GoodReductionUnderIsomorphism
import P.Periods.I.IntegralInvariantThetaSectionSpanning
import P.Periods.A.ArithmeticThetaSystemsViaRetractions
import P.Periods.I.IntegralityOfLatticeSections
import P.Periods.I.InvariantThetaSystemsAndProjectiveCharts
import P.Periods.G.GeometricConnectednessOfGroups

namespace PeriodLatticeRealization

open AbelianVarietyGalois

theorem good_reduction_iff_model_condition : GoodReductionIffSmoothModel := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => good_reduction_of_proper_model K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) := assemble_reduction_away_from_prime hr good_reduction_of_local_group_law local_group_law_of_complex_estimates good_reduction_of_isomorphic2
    (integrality_criterion_of_lattice_sections hr.two_le) (theta_norm_control_via_retract hr.two_le) integral_section_divisibility
    (theta_ratio_norm_control hr.two_le) exists_lattice_action_and_charts K A w
  obtain ⟨E⟩ : Nonempty (CoordinateRankEmbedding w) := (Hypotheses.exists_padic_embedding_above w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, geometrically_connected_of_iso_pullback φ, ⟨φ⟩⟩

end PeriodLatticeRealization
