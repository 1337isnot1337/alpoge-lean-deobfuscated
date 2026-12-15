/- Reading edition
Combines three auxiliary results to establish the conditional reduction used in the
finiteness branch of the proof.
-/

import P.PureShimura.H.HeightDecreaseAssembly
import P.PureShimura.V.ValuativeIntegralityTransport
import P.PureShimura.A.AlgebraicIntegerSpecializationsAndBounds
import P.PureShimura.T.TranscendenceIntegralityTransfer

set_option autoImplicit false

theorem PureShimura2.hLtMulDivSucc.H.X.finiteness_branch_reduction : PureShimura2.hLtMulDivSucc.DomainComparisonMultiplierStage := PureShimura2.hLtMulDivSucc.H.X.assemble_from_equidistribution_and_charts PureShimura2.hLtMulDivSucc.H.F.rescaleUnit PureShimura2.hLtMulDivSucc.H.F.chart_integrality_from_bridge_holds PureShimura2.hLtMulDivSucc.H.SpanProof.transfer_theorem
