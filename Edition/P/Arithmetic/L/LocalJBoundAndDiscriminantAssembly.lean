/- Reading edition
Combines an upper estimate, a radical-membership height bound and a divisibility input to
give a local bound on the j-invariant together with discriminant divisibility.
-/

module
public import P.Arithmetic.T.TorsionFieldAndDivisibilityStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open ArithmeticResults

theorem local_j_bound_and_discriminant_div (hPoleOrder2 : JPoleOrderDivisibleByP) (hLogRadical3 : LogRadicalHeightBound)
    (hCompPrime : CartanImageDeltaThreeDivisible) : LocalJBoundAndDiscriminantDivisibility :=
  fun F _ _ W p hΔ hp hCurveInput hN =>
    ⟨hLogRadical3 F (jInv2 W) p hp (hPoleOrder2 F W p hΔ hp hCurveInput hN), hCompPrime F W p hΔ hp hCurveInput hN⟩

end ArithmeticCore.ExtendedVars.HasNormalizerImage
