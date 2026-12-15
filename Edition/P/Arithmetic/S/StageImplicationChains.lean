/- Reading edition
Packages the list of auxiliary hypotheses into two implication propositions whose
conclusions are the second-stage root reduction and the first-stage membership statement.
-/

module
public import P.Arithmetic.F.FirstStageStatementsAndDegreeBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.SquarefreeHomogeneousForm

def AuxiliaryPolynomialReduction2 : Prop := BoundedWittInverseNumerator → WittArithmeticWeightBounds → TaylorStepMembership → LowWeightTaylorDivisibility → LowWeightTaylorWeightBound → WeightBoundAfterFactorRemoval →
  DistinctPowerProductDivisibility → HomogeneousFactorDecomposition → SecondStageMembership2

def AnnihilationReduction : Prop := BoundedWittInverseNumerator → WittArithmeticWeightBounds → TaylorStepMembership → LowWeightTaylorDivisibility → LowWeightTaylorWeightBound → WeightBoundAfterFactorRemoval →
  DistinctPowerProductDivisibility → HomogeneousFactorDecomposition → MainMembershipStatement

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
