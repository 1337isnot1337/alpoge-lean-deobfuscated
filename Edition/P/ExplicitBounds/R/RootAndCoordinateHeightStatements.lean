/- Reading edition
States bounds for the logarithmic height of a polynomial root and the projective height of
a coordinate vector whose first entry is one.
-/

import P.AdditionalResults.P.PrincipalOpenSpecializationModelsPart2

section

namespace ArithBounds.HeightEstimates5.EffectiveMixedShimuraModelForm

open NumberField Height MvPolynomial Module

def RootLogHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def LogHeightLeSumCoordinateHeights : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

end ArithBounds.HeightEstimates5.EffectiveMixedShimuraModelForm
