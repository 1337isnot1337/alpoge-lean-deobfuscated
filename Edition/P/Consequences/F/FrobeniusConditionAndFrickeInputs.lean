/- Reading edition
Defines when a field automorphism acts as an l-th power Frobenius at a finite prime, and
bundles Kronecker congruence, Puiseux, orbit, and Fricke j-invariant facts into one
hypothesis structure.
-/

module
public import P.Consequences.T.TruncatedPrimeSumsAndJHeightStatements
public import P.Consequences.F.FrickeFunctionsAndModularJStatements
public import P.Consequences.S.SmallDeterminantCompatibilityConditions
public import P.Consequences.M.ModularPolynomialAndOrbitHeightStatements
public import P.Consequences.Q.QExpansionPolynomialInJStatements
public import P.Consequences.S.SmallDegreeOnePrimeStatement
public import P.Consequences.P.PrimeFieldMatrixSubgroupTrichotomy

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



def IsFrobeniusAt2 {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ l) < 1

structure KroneckerFrickeInputs : Prop where
  kronecker : kroneckerCongruence
  puiseuxBound : puiseuxRootBound
  pairEstimate : intertwinerCompatibleMultiples
  singleEstimate : twistedCommutatorCompatibleMultiples
  diagonalPolynomial : PrimeDiagonalModularPolynomial
  symmetric : orbitPolynomialIntegral
  twoVariableExpansion : TwoVariableQExpansionPolynomialInJ
  symmetricFunctions : SymmetricFunctionsPolynomialInJ
  separation : wpDifferenceUnits
  linear : matrixAgreementRigidity
  hReduction7 : jSurjectiveOrbits
  exists_sum_bound : jRamificationOrder
  latticeJ : latticeJEqJ
  frickeInvariant : frickeInvariance
  frickeExpansion : frickeIntegralExpansion
  frickeAction : frickeGaloisAction
  frickeIdentities : frickeRelations

end ArithmeticResults
