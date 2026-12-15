/- Reading edition
Combines the many auxiliary analytic, algebraic, counting and modular inputs to derive the
three main conclusions of the project as a single assembled statement.
-/

import P.Shimura.G.GenericFibersAndSpecialSets
import P.Shimura.N.NoetherianChainsAndUnipotentShifts
import P.Shimura.A.ArithmeticActionAdmissibility

set_option autoImplicit false
namespace MixedShimura3.C
open PureShimura2

theorem main_theorems_of_inputs (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (w0 : FamilyCriterionAndCountableCover) (emb : coordinateEmbeddingExists) (dom : embeddingDomainCorrespondence) (aut : domainAutomorphismProperties) (closed_iff_and_separation : formClosureAndSeparation) (grp : compatibleLevelsExist)
    (coordinate_closed_implies_growth_closed : CoordinateClosedImpliesGrowthClosed) (hPrimeCase : FormClosedImpliesCoordinateClosed) (mod : ProductModelAndOrbitCriterion) (alg : SliceSubvarietyAndDimension) (total_degree_aeval_le_sq : GenericFiberCorrespondence) (hInput59 : weaklySpecialIrreducible) (S : Scheme2) (hScheme3 : jacobianControlledLociFinite S) (zp : ZilberPink2) :
    graphZilberPink ∧ maximalAtypicalFinite ∧ heckeDenseIsWeaklySpecial :=
  have t := HasLocalProductExpansion.main_statement_of_inputs3 a x.lv y.pd trace_mul_neg l1 w0 emb dom aut closed_iff_and_separation grp coordinate_closed_implies_growth_closed hPrimeCase (PeriodBridge.arithmetic_transport_step a x y trace_mul_neg) total_degree_aeval_le_sq hInput59 FieldEmbeddingTransfer.orbit_special_criterion mod alg ⟨S, hScheme3⟩
  ⟨t, FieldEmbeddingTransfer.field_embedding_transfer3.1 zp, FieldEmbeddingTransfer.field_embedding_transfer3.2 FieldEmbeddingTransfer.orbit_special_criterion t⟩

end MixedShimura3.C
