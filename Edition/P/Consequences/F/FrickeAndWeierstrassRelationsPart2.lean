/- Reading edition
Combines orbit polynomial integrality, j-invariant orbit classification and lattice
compatibility to establish Fricke transformation, expansion, Galois and Weierstrass
difference properties.
-/

module
public import P.Consequences.F.FrickeRelationsFromLatticeInvariantPart2
public import P.Consequences.T.TorsionWeierstrassModularTransformationPart2
public import P.Consequences.S.ScaledFrickeIntegralExpansions
public import P.Consequences.C.CyclotomicWpDifferenceUnitExpansions
public import P.Consequences.F.FrickeFirstCoefficientDifferencePart2

@[expose] public section

namespace ArithmeticResults

theorem fricke_and_wp_properties_of_orbits (hS : orbitPolynomialIntegral) (hIndexJ : jSurjectiveOrbits) (hL : latticeJEqJ) :
    weierstrassPTransform ∧ frickeInvariance ∧ frickeIntegralExpansion ∧ frickeGaloisAction ∧ frickeRelations ∧
      wpDifferenceUnits ∧ frickeFirstCoeffDifference :=
  ⟨weierstrass_p_transform, fricke_invariance, fricke_integral_expansion, fricke_galois_action, fricke_relations_of_lattice_j hL,
    wp_difference_units_of_orbits hS hIndexJ, fricke_first_coeff_difference⟩

end ArithmeticResults
