/- Reading edition
Combines orbit and lattice j hypotheses to establish transformation laws, Fricke
integrality, Galois action, power relations, Weierstrass difference units and first
coefficient differences.
-/

module
public import P.Consequences.M.MatrixAgreementAndModularLifting
public import P.Consequences.F.FrickePowerRelationsFromLatticeJ
public import P.Consequences.L.LatticeScalingAndFrickeInvariance
public import P.Consequences.F.FrickeSeriesIntegralityAndGaloisAction
public import P.Consequences.I.IntegralWeierstrassDifferenceUnits
public import P.Consequences.F.FirstFrickeCoefficientDifferences

@[expose] public section

namespace ArithmeticResults.recursiveStep

theorem fricke_properties_of_orbit_integrality (hS : orbitPolynomialIntegral) (hIndexJ : jSurjectiveOrbits) (hL : latticeJEqJ) :
    weierstrassPTransform ∧ frickeInvariance ∧ frickeIntegralExpansion ∧ frickeGaloisAction ∧ frickeRelations ∧
      wpDifferenceUnits ∧ frickeFirstCoeffDifference :=
  ⟨weierstrass_p_transform, fricke_invariance, fricke_integral_expansion, fricke_galois_action, fricke_relations_of_lattice_j hL,
    wp_difference_units_of_orbits hS hIndexJ, fricke_first_coeff_difference⟩

end ArithmeticResults.recursiveStep
