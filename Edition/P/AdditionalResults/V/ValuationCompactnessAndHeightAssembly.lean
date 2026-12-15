/- Reading edition
Combines the finite witness theorem with a uniform valuation estimate to establish
compactness and height control for valuation subrings.
-/

import P.AdditionalResults.C.CurveHeightAndSpecializationInputs
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.U.UltrafilterCompactnessForValuations

set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms.ValuationCompactness2

theorem hCompact2 : PartialHomomorphisms.ValuationCompactnessAndBounds := by
  intro Ω R _ _ _ _
  refine ⟨fun A q hY h => exists_finite_subcover_of_valuation_subrings A q hY h, fun ι _ y f h => ?_⟩
  obtain ⟨T, hT⟩ := exists_finset_uniform_valuation_bound (Ω := Ω) y f fun hf O hO hlt => by
    have pos : (⊥ : O.ValueGroup) < O.valuation f :=
      lt_of_le_of_lt bot_le (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hf))
    exact absurd (h O hO) (not_le.2 ((Finset.sup_lt_iff pos).2 fun i _ => hlt i))
  exact ⟨T, fun O => hT O _ _ (UniformBounds2.one_le_height7 _ O) (fun c m => UniformBounds2.valuation_le_inv_height (fun c : T => algebraMap Ω R c) O ⟨c, m⟩)
    (UniformBounds2.valuation_le_maxValuation O y)⟩

end PartialHomomorphisms.ValuationCompactness2
