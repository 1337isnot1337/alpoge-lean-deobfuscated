/- Reading edition
Bounds p − 1 by the product of two field degrees and the size of a restricted Galois orbit
of a primitive pth root of unity.
-/

module
public import P.Consequences.C.CyclotomicAbsoluteValueReduction
public import P.Consequences.I.InertiaOrbitProductAbsoluteValue

namespace ArithmeticResults

public theorem primitive_root_orbit_degree_bound : CyclotomicInertiaOrbitBound :=
  cyclotomic_valuation_reduction inertia_orbit_product_descent

end ArithmeticResults
