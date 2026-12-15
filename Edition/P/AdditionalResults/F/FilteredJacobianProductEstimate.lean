/- Reading edition
Establishes a filtration membership statement for scaled Jacobian products multiplied by
auxiliary coordinate monomials under the stated field tower and filtration hypotheses.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.L.LaurentMonomialsAndFilteredJacobians

set_option autoImplicit false
namespace UniformBounds2.AdaptedBasisBounds
open Coordinates4 (Qbar)

theorem filtered_jacobian_product_estimate : UniformBounds2.chart_factor_mem_filtration := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g M x Ψ a X l e h δ lam W ρ w c c₀ hFourthRoots sub top ch hJ standardInterpretation algRoot hρ γ hγ v hv
  letI : Algebra Qbar K := ((algebraMap F K).comp (algebraMap Qbar F)).toAlgebra
  haveI : IsScalarTower Qbar F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Qbar K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply Qbar F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  obtain rfl := ch.mon.1
  exact Descent6.scaled_jacobian_product_mem_filtration tb f g (fun _ m => Submodule.subset_span m) hFourthRoots.one.1 hFourthRoots.mul hFourthRoots.wr hFourthRoots.ext sub top ch.ne.1 ch.ne.2 ch.mem.1 ch.mem.2 ch.mon.2 hJ standardInterpretation algRoot.2 hρ γ hγ v hv

end UniformBounds2.AdaptedBasisBounds
