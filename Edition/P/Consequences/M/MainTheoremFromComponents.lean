/- Reading edition
Combines uniformization, scaling, reduction, Galois compatibility, algebraicity, field
degree and final assembly statements to deduce the main elliptic torsion result.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

theorem main_theorem_of_components3 (hUniformization6 : NormalizedUniformizationFromBasic) (hScale2 : LatticeScaling)
    (hLatticeCoordBound : ReducedPeriodPairExists) (hAdd : GaloisAdditionCompatible) (hCompat28 : TorsionAlgebraicity)
    (hCombine8 : TorsionCoordinateGalois) (hInvariant : GaloisImageFieldBoundFromHyp) (exists_polynomial_data : CubicRootFieldBound)
    (hCriterion2 : FinalAssemblyStatement) : TorsionDataFromUniformization := by
  intro hU hKeyLe hTB hSA
  exact hCriterion2 hU hScale2 hLatticeCoordBound (hInvariant hSA) exists_polynomial_data
    (hCombine8 (hUniformization6 hKeyLe) (hCompat28 hU hKeyLe hTB) hAdd)

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
