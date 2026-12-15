/- Reading edition
Defines when a map on pairs of rational coordinate vectors acts through a single complex
matrix after applying the period map.
-/

import P.AdditionalResults.L.LargeLibraryUmbrellaBundle
import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.T.ThetaTorsionActionCompatibility

namespace Jacobian2

open AbelianVarietyArithmetic ThetaArithmetic Torsion5 Transcendence.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def UniformizationHoms (Ω : Matrix n n ℂ) (φ : RatCharSpace n → RatCharSpace n) : Prop :=
  ∃ N : Matrix n n ℂ, ∀ a, remaining_condition Ω (withTensor (φ a)) = N *ᵥ remaining_condition Ω (withTensor a)

end Jacobian2
