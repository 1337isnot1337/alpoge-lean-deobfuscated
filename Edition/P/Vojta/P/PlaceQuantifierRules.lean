/- Reading edition
Assembles the place quantifier statement by packaging lemmas showing that quantification
over places preserves definability under the given frame and degree hypotheses.
-/

import P.Vojta.S.SumsOverZeroPlaces
noncomputable section
namespace ArithmeticCore.Vojta
open ValuedFunctionFields ZeroDivisorSums

theorem place_quantifiers_statement_holds : PlaceQuantifiersStatement := by
  intro L dl auxData pl fd _ kl pb
  exact ⟨pb,
    fun hc hR => definable_exists_place pb hc hR,
    fun hc hR => definable_forall_place dl pb hc hR,
    fun hc hQ hQ' => definable_place_eq fd dl kl pb hc hQ hQ',
    fun hc hQ hφ => definable_val L dl auxData kl pb hc hQ hφ,
    fun hc hQ hφ => definable_order_eq_one L dl fd kl pb hc hQ hφ,
    fun hc hSpec hQ hφ => definable_ge_family L dl fd kl pb hc hSpec hQ hφ,
    fun hc hSpec2 hφ => definable_degree_le L dl pl fd kl pb hc hSpec2 hφ,
    fun hc hX hQ => definable_frame_K_eq_zero L dl fd kl pb hc hX hQ,
    fun hc hX hWeight27 hφ => definable_mem_riemannRoch L dl fd kl pb hc hX hWeight27 hφ,
    fun hc hX hWeight27 hCond hφ => definable_span_eq_riemannRoch L dl fd kl pb hc hX hWeight27 hCond hφ,
    fun hc tg => definable_genus_eq L dl fd kl pb hc tg,
    fun hc hφ h0 hψ => definable_finsum_over_zeros L dl auxData pl fd kl pb hc hφ h0 hψ⟩

end ArithmeticCore.Vojta
