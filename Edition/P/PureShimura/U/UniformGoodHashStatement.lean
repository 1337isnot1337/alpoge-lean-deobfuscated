/- Reading edition
Defines the uniform statement that every local datum beyond an effective prime threshold
satisfies the good-hash predicate, with a constant depending only on the base data.
-/

import P.PureShimura.P.PolynomialCongruencesAgainstSpecialPoints
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2 MvPolynomial
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p) {M : ℕ} (N : ℕ) (a a' : normProduct.GaussianRayAgreement e.w C e.s M)
  (κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) {A : Type} [CommRing A] (j : e.W →+* A)
def GoodHashUniform : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 34)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => LocalHypotheses e
end PureShimura2.LatticeModel
