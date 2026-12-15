/- Reading edition
Uses the normalized number field height identity and a reduction for individual rule
pieces to establish the sum product estimate for injective placements.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.H.HeightBoundedCommonDenominators
set_option autoImplicit false

theorem CanonicalHeights2.P.sum_product_of_injective_placement (he : CanonicalHeights2.HeightNormalization) : CanonicalHeights2.CoordinateDenominatorBound := by
  intro ι _ k x fd m
  obtain ⟨N, a, b, c⟩ := CanonicalHeights2.P.IntegralEmbeddings.exists_denominator_log_le_degree_mul_height k (CanonicalHeights2.one2 x) none rfl (fun o => o.rec k.one_mem m) CanonicalHeights2.ht fun F _ _ => he (Option ι) F
  exact ⟨N, a, b, fun v n u i => c v n u (some i)⟩
