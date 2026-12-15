/- Reading edition
Packages properness, lifting, duality and related established results into the auxiliary
parameter estimates required for Néron models.
-/

import P.AbelianHeights.N.NeronHeightBoundAssembly
import P.AbelianHeights.N.NeronLocalRingContainment
import P.AbelianHeights.P.ProperModelValuativeDomination
import P.AbelianHeights.C.ChartFromGaussValuation
import P.AbelianHeights.C.ChartStabilityUnderBaseChange
import P.AbelianHeights.C.ConductorSubmoduleHeightBound
import P.AbelianHeights.S.SmoothLocalRingsOfModels
import P.AbelianHeights.T.TopFormNonvanishingIdeal
import P.AbelianHeights.N.NeronHeightTransferProof
import P.AbelianHeights.R.RegularTopFormsLocalGlobal
import P.AbelianHeights.T.ThetaModelHeightAssembly
import P.AbelianHeights.F.FinalHeightBoundArithmetic
import P.AbelianHeights.F.FormHeightBaseChangeInvariance
import P.AbelianHeights.V.ValuationDescentAssembly
import P.AbelianHeights.C.ChartToDerivationChartAssemblyPart2
import P.AbelianHeights.T.ThetaBoundAssemblyPart2
import P.AbelianHeights.N.NeronConductorAssembly
import P.AbelianHeights.D.DerivationChartImpliesScaledCharts

namespace ArithmeticCore.Effective.TwoPoleHeights
open ArithmeticCore.AbelianHeights2.Neron2

theorem neron_auxiliary_parameter_estimates : AuxiliaryParameterEstimates where
  separated5 := neron_local_ring_contained
  proper := valuation_ring_dominates_local_ring
  localSectionsAt := local_rings_smooth
  galoisAction3 := regular_top_form_local_global
  equivariant_lift_exists := neron_conductor_assembly
  up := chart_baseChange_stable
  semistable_unramified_extension := chart_of_gauss_valuation
  series2 := valuation_descent_assembly_holds
  taylor := chart_implies_derivation_chart
  degree22 := derivation_chart_implies_scaled_holds
  dimension4 := theta_bound_assembly
  degree := formIdeal_height_bound
  down := formHeight_baseChange_invariant
  period3 := form_nonzero_assembly
  theta := theta_height_assembly
  smooth := final_bound_assembly
  top := neron_height_transfer

end ArithmeticCore.Effective.TwoPoleHeights
