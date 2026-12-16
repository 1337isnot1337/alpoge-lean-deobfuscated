/- Reading edition
Proves a diagonal selection principle where, if for each n eventually some witness
satisfies all conditions up to n, then one choice function eventually satisfies every
condition.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
set_option autoImplicit false

namespace DerivationHeights.Homogeneous3
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground ENNReal
noncomputable section

theorem hom_isSaturated : CountableSaturation := fun σ _ c h =>
  (σ.diagonal2 (fun n i t => ∀ m ≤ n, c m i t) (fun _ _ _ _ l a m b => a m (b.trans l)) h).imp fun _ a n =>
    (a n).mono fun _ b => b n le_rfl

end
end DerivationHeights.Homogeneous3
