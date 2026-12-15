/- Reading edition
Derives the uniform bound on automorphism groups of function fields of good-reduction
varieties from the core foundations, using a computable bounding map supplied by them.
-/

import P.Varieties.F.FinitenessReductionRoadmap
import P.Varieties.A.AutomorphismCountOfGenericPoints
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B ProjectiveVarieties2.C ProjectiveVarieties2.K.GeneralPosition2

namespace ProjectiveVarieties2.L

theorem automorphism_count_of_foundations : CoreFoundations → automorphismCountBound2 := by
  intro o
  obtain ⟨G, hGComputable, h⟩ := o.maps
  refine ⟨fun σ => G (σ + 1), hGComputable.comp Computable.succ, ?_⟩
  intro σ N n d K _ _ S hσ I R _ _ x g f
  obtain ⟨gt, T, ξ, a, b, c⟩ := C.GenericPointModels.exists_model_of_bounded_representation o g f
  exact C.GenericPointModels.card_algEquiv_le_card_algHom.trans (h _ R (σ + 1) N _ ξ (by omega) ⟨T, fun A u => (a A u).trans (by omega), rfl⟩ b c R gt)

end ProjectiveVarieties2.L
