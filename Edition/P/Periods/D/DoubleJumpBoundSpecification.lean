/- Reading edition
Defines a fast growth condition and its iteration jump, then formulates double jump
estimates for torsion, presentation, dense orbit, and theta length bounds.
-/

import P.AdditionalResults.A.AbelianVarietyEnumerationTransfer
import P.Periods.D.DenseOrbitThetaHeightTransfer
import P.Periods.C.ComputableThetaLengthBoundFormulas

namespace PeriodLatticeRealization.Closed2

def Good (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def jump2 (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def sumArgs (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

open Witnesses in
def DoubleJumpBounds : Prop := ∀ G, Good G →
  (∀ g d k, pairedDimensionHeightBound G (sumArgs G) (g, d, k) ≤ jump2^[2] G (g + d + k)) ∧
  (∀ g d, torsionDimBound G (sumArgs G) g d ≤ jump2^[2] G (g + d)) ∧
  (∀ b n, let S := searchBound b n (uniformLevelHeightBound G (sumArgs G) b)
    (dimensionAdjustedFactorialBound b S).factorial + projectivePresentationBound b n S + presentationCoefficientBound b n S +
      AbelianVarietyEnumeration.enumerationBound G (sumArgs G) b n ≤ jump2^[2] G (b + n)) ∧
  (∀ g k N n, denseOrbitThetaHeightConstant G (sumArgs G) g k N n ≤ jump2^[2] G (g + k + N + n)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ k n, e k n ≤ G (k + n)) → (∀ k n, C k n ≤ G (k + n)) →
    ∀ g N d, thetaLowerLengthBound e C g N d ≤ jump2^[2] G (g + N + d)

end PeriodLatticeRealization.Closed2
