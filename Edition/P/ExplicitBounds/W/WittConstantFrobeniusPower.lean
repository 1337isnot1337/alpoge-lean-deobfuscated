/- Reading edition
Defines the composite of the Witt constant coefficient map with n − 1 Frobenius iterations
and gives the corresponding universal coordinate polynomial.
-/

import P.ExplicitBounds.P.PeriodTransferConditions

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def frobeniusConstantCoeff3 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

def frobeniusVariable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) :
    Construction6.TruncWittPoly K n ι :=
  (wittVariables p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

theorem frobenius_constant_coeff_apply2 {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [CommRing S] [CharP S p]
    (y : WittVector p S) : frobeniusConstantCoeff3 p n S y = y.coeff 0 ^ p ^ (n - 1) :=
  rfl

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
