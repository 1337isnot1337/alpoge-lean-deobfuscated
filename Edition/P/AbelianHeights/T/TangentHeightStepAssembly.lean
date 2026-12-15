/- Reading edition
Assembles the tangent height step from separately proved nondegeneracy, rank, height bound
and height inequality chain alternatives through the corresponding reduction lemma.
-/

module
public import P.AbelianHeights.A.ArithmeticHeightGapAssembly
public import P.AbelianHeights.N.NondegeneracyAlternativeProof
public import P.AbelianHeights.R.RankAlternativeForTangentMinors
public import P.AbelianHeights.H.HeightBoundFromSmallMinimalPolynomials
public import P.AbelianHeights.H.HeightInequalityChainProof

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem main_result_of_auxiliary_bounds : ForwardStepReduction3 :=
  ForwardStepReduction3.boxGapReduction_holds ForwardStepReduction3.nondegeneracy_alternative_holds ForwardStepReduction3.rank_alternative_holds ForwardStepReduction3.height_bound_holds ForwardStepReduction3.height_inequality_chain_holds

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
