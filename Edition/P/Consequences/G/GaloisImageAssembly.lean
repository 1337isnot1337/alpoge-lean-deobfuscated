/- Reading edition
Applies a combining lemma to existing components to derive the large Galois image
statement from period-pair, uniformization, and torsion-product hypotheses.
-/

module
public import P.Consequences.M.MainTheoremFromComponents
public import P.Consequences.N.NormalizedWeierstrassParametrization
public import P.Consequences.L.LatticeScalingTransfer
public import P.Consequences.R.ReducedPeriodPairBasis
public import P.Consequences.G.GaloisCompatibleGroupLaw
public import P.Consequences.A.AlgebraicityOfTorsionCoordinates
public import P.Consequences.T.TorsionCoordinatesViaUniformization
public import P.Consequences.G.GaloisImageFieldDegreeBound
public import P.Consequences.R.RootFieldDegreeBounds
public import P.Consequences.T.TwoTorsionAndFinalAssembly

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

open AnalyticTorsion in
theorem galois_image_assembly : TorsionDataFromUniformization :=
  main_theorem_of_components3 normalized_uniformization_holds scaling_transfer_holds reduced_period_pair_exists
    galois_addition_compatible_holds prime_torsion_coords_algebraic_holds torsion_galois_coords_holds
    galois_image_field_bound_holds cubic_root_field_bound_holds final_assembly_holds2

end ArithmeticResults.EllipticTorsionTheory
