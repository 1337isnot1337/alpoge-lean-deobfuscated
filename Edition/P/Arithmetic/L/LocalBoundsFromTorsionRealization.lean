/- Reading edition
Assembles torsion product valuation bounds, a geometric product identity, variable changes
and theta weight data into the local j-bound and discriminant divisibility statement.
-/

module
public import P.Arithmetic.L.LocalJBoundAndDiscriminantAssembly
public import P.Arithmetic.G.GaloisActionOnTorsionCoordinates
public import P.Arithmetic.U.UnipotentNormalizerTriviality
public import P.Arithmetic.C.CubeRootTrivialityInCommutant
public import P.Arithmetic.T.TorsionFieldDegreeAndValuationTransfer
public import P.Arithmetic.P.PoleDivisibilityHeightBound
public import P.Arithmetic.T.TorsionCubicAndDiscriminantOrders
public import P.Arithmetic.C.CartanTorsionAndDiscriminantOrders

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open ArithmeticResults

theorem local_bounds_of_torsion_realization : LocalBoundsOfTorsionRealization :=
  fun hlocal hbasis hLocalAux hSymm8 hNorm hIntegral51 hPairing5 =>
    local_j_bound_and_discriminant_div
      (torsion_valuation_transfer_of_inputs hlocal hbasis (torsion_coordinates_of_basis hbasis) eq_one_of_normalizes_of_pow_p)
      local_height_le_of_pole_divisibility
      (cartan_discriminant_order_dvd_three (discriminant_order_dvd_three_of_inputs hbasis hLocalAux)
        (torsion_coordinates_of_basis hbasis) eq_one_of_cube_eq_one_of_commutes hSymm8 hNorm hIntegral51 hPairing5)

end ArithmeticCore.ExtendedVars.HasNormalizerImage
