/- Reading edition
Deduces integer-power scaling for a number field height predicate from a bridge relating
it to the logarithmic height via the standard integer-power height identity.
-/

module
public import P.Roth.N.NormalizedHeightAndRadicalReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem height_zpow_of_logHeight_bridge : IntPowFromNormalization := by
  intro hB K _ _ a i
  rw [hB.1 K (a ^ i), hB.1 K a, Height.logHeight₁_zpow, Nat.cast_natAbs,
     Int.cast_abs, mul_div_assoc]

end ArithmeticCore.Roth2.Subspace2
