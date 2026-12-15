/- Reading edition
Assembles four component results into the box estimates statement, combining the separate
estimates into the full bound.
-/

module
public import P.AbelianHeights.C.ConeIdealRelations
public import P.AbelianHeights.A.AnalyticPartnerCompatibility
public import P.AbelianHeights.P.PartnerCompatibilityViaDualNumbers

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem boxEstimatesHold_proof : BoxEstimatesHold :=
  BoxEstimatesHold.tangent_criterion_of_generic_conditions BoxEstimatesHold.ideal_relations_hold BoxEstimatesHold.analytic_partner_compatibility_holds BoxEstimatesHold.tangent_vectors_compatible

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
