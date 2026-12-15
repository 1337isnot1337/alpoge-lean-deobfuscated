/- Reading edition
Defines, for an integer 2×2 matrix X and a point τ of the upper half plane, the complex
number det X divided by the automorphy factor cτ + d.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinates
public import P.Consequences.W.WeierstrassPointConstructionAndMap
public import P.Consequences.A.AffinePointMapToEqualCurve

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

noncomputable def detAutomorphyQuotient (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℂ :=
  (X.det : ℂ) / ((X 1 0 : ℂ) * τ + X 1 1)

end ArithmeticResults.DegreeTheory
