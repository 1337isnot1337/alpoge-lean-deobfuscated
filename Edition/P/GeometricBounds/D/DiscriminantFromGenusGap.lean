/- Reading edition
Derives the discriminant facts, including a unique monic discriminant and the
determinant-squared transformation rule for Gram determinants, from the genus gap and
plane equation facts.
-/

import P.GeometricBounds.M.MonicGramDiscriminantUniqueness
import P.GeometricBounds.D.DiscriminantUnderRingEnlargement

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem discriminant_facts_holds : GenusGapToDiscriminant := fun hG hF A γ k φ f hA hk hφ hf =>
  ⟨exists_unique_monic_discriminant hF hA hk hφ hf,
    fun _ _ _ T hM => gram_eq_det_sq_mul_of_basis_change ((hF A γ k φ f hA hk hφ hf).2.2.1 T) hM,
    fun _ _ hD hb => hD.traceGramDet_eq_const_mul_eval hF hA hk hφ hf hb,
    fun _ _ i _ _ hB hm hm' hD hD' => discriminant_eq_mul_sq_of_le hG hF i hA hB hk hφ hf hm hm' hD hD'⟩

end ArithmeticCore.MilnorWood2.LaurentBasics
