/- Reading edition
Shows applying a field automorphism of ℂ to the coefficients of the torsion coordinate
series equals the same series built from the conjugated parameter.
-/

module
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem map_torsionCoordinateSeries (σ : ℂ ≃+* ℂ) (p a : ℕ) (w : ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (torsionCoordinateSeries p a w) = torsionCoordinateSeries p a (σ w) := by
  ext N
  simp only [PowerSeries.coeff_map, torsionCoordinateSeries, PowerSeries.coeff_mk, map_add, map_sub, map_sum,
    map_mul, map_natCast, apply_ite (σ : ℂ →+* ℂ), map_pow, map_inv₀, map_div₀, map_one, map_ofNat,
    map_zero, RingHom.coe_coe]

end ArithmeticResults
