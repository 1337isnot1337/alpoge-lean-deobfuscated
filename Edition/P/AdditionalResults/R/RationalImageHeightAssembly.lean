/- Reading edition
Uses a bounded field extension hypothesis with dual derivations on a single transcendental
generator to derive a statement about rational images and canonical height bounds.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.J.JacobiansOverTranscendenceBases
import P.AdditionalResults.R.RootBoundsAndHeightDenominators
set_option autoImplicit false

namespace UniformBounds2.AdaptedBasisValuations
open DerivationHeights.Frame2.J

theorem embed2 (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) : UniformBounds2.RationalCurveNotGeneralType := by
  intro K L _ _ _ _ t tr top gt
  obtain ⟨D, du⟩ := exists_dual_derivations9 (isTranscendenceBasis_singleton tr top)
  obtain ⟨m, m0, g, hgSpec, h⟩ := (hundred_le_lam K L gt.1 Unit _ D ⟨gt.1, isTranscendenceBasis_singleton tr top, du⟩ Unit fun _ => t).1 gt
  refine no_uniform_derivation_valuation_bound tr top (D ()) ((du () ()).trans (if_pos rfl)) m0 hgSpec fun O hO o => ?_
  obtain ⟨u, hu, b⟩ := h O ⟨hO, o⟩
  refine ⟨u (), hu (), b.trans ?_⟩
  rw [map_log_jacobian_det, Matrix.det_unique]
  exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ (le_max_left _ _))

end UniformBounds2.AdaptedBasisValuations
