/- Reading edition
Combines uniformization, scaling, reduction, Galois compatibility, algebraicity, field
degree and final assembly statements to deduce the main elliptic torsion result.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

theorem main_theorem_of_components3 (hUniformization6 : NormalizedUniformizationFromBasic) (hStep79 : LatticeScaling)
    (hReducedPair2 : ReducedPeriodPairExists) (hAdd : GaloisAdditionCompatible) (hTorsionAlg2 : TorsionAlgebraicity)
    (hCombine8 : TorsionCoordinateGalois) (hGaloisField : GaloisImageFieldBoundFromHyp) (exists_polynomial_data : CubicRootFieldBound)
    (hFinal51 : FinalAssemblyStatement) : TorsionDataFromUniformization := by
  intro hU hScale hLatticeCoordBound2 hSA
  exact hFinal51 hU hStep79 hReducedPair2 (hGaloisField hSA) exists_polynomial_data
    (hCombine8 (hUniformization6 hScale) (hTorsionAlg2 hU hScale hLatticeCoordBound2) hAdd)

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
