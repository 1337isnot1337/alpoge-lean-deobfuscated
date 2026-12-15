/- Reading edition
Proves that a coordinate change with nonzero Jacobian induces a Cartier operator
satisfying the Jacobian-weighted transformation formula.
-/

import P.AdditionalResults.D.DerivationFramesAndCartierReduction
import P.AdditionalResults.C.CartierJacobianChangeOfVariables
set_option autoImplicit false

namespace DerivationHeights.Frame2

theorem segre_closed_of_polynomial_maps : boundedHeightCoordinateReduction := by
  intro p k L σ _ _ _ _ _ _ _ z D hp hF C h hC hCp
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let C' : L →+ L := AddMonoidHom.mk' (fun g => C (g * base_scale_input D h) / base_scale_input D h) fun a b => by rw [add_mul, map_add, add_div]
  have e : ∀ g, C' g = C (g * base_scale_input D h) / base_scale_input D h := fun _ => rfl
  have lin : ∀ a b, C' (a ^ p * b) = a * C' b := fun a b => by rw [e, e, mul_assoc, hC.lin, mul_div_assoc]
  have mon : ∀ α : σ → Fin p, C' (∏ i, h i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := fun α => by
    rw [e, div_eq_iff hCp]
    exact CartierChangeOfVariables.cartier_monomial_mul_jacobian hF.dual hC.gen hC.lin hC.mon h α
  exact ⟨C', ⟨CartierChangeOfVariables.exists_frobenius_expansion hC.gen lin mon, lin, mon⟩, fun g => by rw [e, div_mul_cancel₀ _ hCp]⟩

end DerivationHeights.Frame2
