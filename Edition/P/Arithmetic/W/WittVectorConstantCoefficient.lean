/- Reading edition
Defines the ring homomorphism from p-typical Witt vectors over a commutative ring to that
ring given by taking the constant coefficient.
-/

import P.Arithmetic.W.WeightedHomogeneousCoefficientProducts
import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section
variable {R : Type} [CommRing R]
end

def wittConstCoeff {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

end ArithmeticCore.D
