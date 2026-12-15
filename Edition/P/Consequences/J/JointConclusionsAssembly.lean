/- Reading edition
Combines Kronecker congruences, Puiseux root bounds, Fricke function facts, j-function
properties, local-to-global height estimates and the subgroup trichotomy to obtain the
joint conclusions.
-/

module
public import P.Consequences.E.ExceptionalJExclusionAndTorsionReduction
public import P.Consequences.A.AuxiliaryElementsForPairedTorsionHeights

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem auxiliary_data_implies_joint_conclusions (hKr : kroneckerCongruence) (hPuiseux2 : puiseuxRootBound)
    (hIntertwiner2 : intertwinerCompatibleMultiples) (hTwisted2 : twistedCommutatorCompatibleMultiples)
    (hModPoly : PrimeDiagonalModularPolynomial) (hOrbitIntegral2 : orbitPolynomialIntegral) (hTwoVarQExp2 : TwoVariableQExpansionPolynomialInJ)
    (hKFInput : SymmetricFunctionsPolynomialInJ) (hWpUnits3 : wpDifferenceUnits) (hRigidity6 : matrixAgreementRigidity)
    (hJSurj3 : jSurjectiveOrbits) (hJRamification2 : jRamificationOrder) (hLatticeJ2 : latticeJEqJ) (hFricke2 : frickeInvariance) (hFrickeExpansion3 : frickeIntegralExpansion)
    (hFrickeGalois : frickeGaloisAction) (hFrickeRel2 : frickeRelations) (hPairedData : PairedTorsionEvaluationData) (hLocalGlobal2 : LocalToGlobalHeightEstimate)
    (hSmallSplit : SmallSplitPrimeOutsideSet) (hD : MatrixSubgroupTrichotomy) (hTorsionProduct4 : GeometricTorsionProductIdentity) : AuxiliaryDataImpliesJointConclusions := by
  intro hL
  have hT : KroneckerFrickeInputs := ⟨hKr, hPuiseux2, hIntertwiner2, hTwisted2, hModPoly, hOrbitIntegral2, hTwoVarQExp2, hKFInput, hWpUnits3, hRigidity6, hJSurj3, hJRamification2,
    hLatticeJ2, hFricke2, hFrickeExpansion3, hFrickeGalois, hFrickeRel2⟩
  exact ⟨torsion_reduction_of_subgroup_trichotomy hT hPairedData hLocalGlobal2 hSmallSplit hD hTorsionProduct4 hL,
    paired_torsion_height_reduction hT hPairedData hLocalGlobal2 hSmallSplit hL⟩

end ArithmeticResults
