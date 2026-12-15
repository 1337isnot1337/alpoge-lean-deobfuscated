/- Reading edition
Proves the algebraic degree bound with the explicit computable function (σ² + 1)^σ, using
closure of computable functions under arithmetic operations.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.D.DerivationTaylorDegreeBound

open SmoothHypersurfaces2.Vojta
namespace ProjectiveVarieties2.W

theorem degree_bound_holds : DirectionsIncluded → ArithmeticComputability2 → algebraicDegreeBound := fun _ e =>
  ⟨fun σ => (σ * σ + 1) ^ σ, ((e _ _).2 ((e _ _).2 ((e _ _).2 Computable.id Computable.id).2.1 (Computable.const 1)).1 Computable.id).2.2.1,
    fun σ c h _ _ _ _ _ _ G x t => Reduction21.exists_bounded_minimal_polynomial σ ((Fintype.card_fin c).trans_le h) G x t⟩
end ProjectiveVarieties2.W
