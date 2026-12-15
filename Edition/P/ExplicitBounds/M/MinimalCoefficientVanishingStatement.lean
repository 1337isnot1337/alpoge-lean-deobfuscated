/- Reading edition
Formulates a criterion for minimal-degree coefficients of a polynomial relation to vanish
under specialization when derivations act diagonally on the evaluation coordinates.
-/

import P.Vojta.E.EffectiveAlgebraicSizeReductions

section

noncomputable section

namespace ArithBounds.DifferentialSpecialization.PolynomialBounds7.IsBounded3
open MvPolynomial

def MinimalDegreeCoefficientVanishing : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

end ArithBounds.DifferentialSpecialization.PolynomialBounds7.IsBounded3
