/- Reading edition
Proves the enumeration statement for abelian varieties with good reduction away from 2δ by
transferring the corresponding result through the bridge equivalence of encodings.
-/

import P.AdditionalResults.G.GoodReductionEnumerationStatement
import P.AdditionalResults.A.AbelianVarietyBridgeTransfer
import P.Periods.C.ComputableGoodReductionEnumeration

namespace PeriodLatticeMain

open NumberField IntermediateField AbelianVarietyGalois PeriodLatticeRealization

theorem good_reduction_away_iff_enumeration {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {b : ℕ} {δ : 𝓞 K} :
    A.GoodReductionAwayFrom b δ ↔ PeriodLatticeRealization.GoodReductionAwayFrom b (δ : K) A.toAbelianVarietyData :=
  and_congr_right' (forall_congr' fun w => ⟨fun h E u => good_reduction_iff_enumeration.1 (h ((norm_eq_one_iff_not_mem E δ).1 u)), fun h u =>
    (Hypotheses.exists_padic_embedding_above w).elim fun E => good_reduction_iff_enumeration.2 (h ⟨E.p, E.e, E.above⟩ ((norm_eq_one_iff_not_mem _ δ).2 u))⟩)

theorem good_reduction_enumeration_of_bridge {L b} (h : EnumeratesGoodReductionEncodings L b) : isGoodReductionEnumeration L b := by
  intro α _ δ d o
  have e {x} {A : AbelianVariety2 ℚ⟮α⟯} : QuotientRepresentation x A ↔ PeriodLatticeRealization.QuotientRepresentation x A.toAbelianVarietyData :=
    and_congr_right' (and_congr_right' tangent_realization_iff_enumeration)
  have c : (((2 * δ : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Algebraic2) = 2 * ((δ : ℚ⟮α⟯) : Algebraic2) := rfl
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  rw [← c] at p q
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨toAbelianVariety6 A, good_reduction_away_iff_enumeration.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (good_reduction_away_iff_enumeration.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem good_reduction_enumeration_holds : goodReductionEnumerationStatement := fun c => (PeriodLatticeRealization.good_reduction_enumeration_holds c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, good_reduction_enumeration_of_bridge h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => good_reduction_enumeration_of_bridge (h.2 b)⟩

end PeriodLatticeMain
