/- Reading edition
Defines iterated Witt Frobenius, a coordinate character polynomial with reversed Frobenius
indices, and a finite product of character factors evaluated at negated iterates.
-/

import P.CoordinateModels.G.GaloisImageLiftExistence

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def iterateWittFrobenius {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def wittCharacterProduct (y : CoordinateFamily p ι K) : CoordPolynomial K dep :=
  ∏ β : CoordIndex dep, wittCharacterSeries c (dep β.1.1)
    (WittVector.map (C : K →+* CoordPolynomial K dep) (iterateWittFrobenius p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def negativePrefixProduct (D : ℕ) (n : CoordIndex dep → ℕ → A) (β : CoordIndex dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, wittCharacterSeries c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-iterateWittFrobenius p i ξ)) (n β i)

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
