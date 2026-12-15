/- Reading edition
Proves the enumeration statement for abelian varieties with good reduction away from δ by
transferring the parallel formalization result through the encoding equivalence.
-/

import P.AdditionalResults.G.GoodReductionEnumerationTransfer
import P.AdditionalResults.E.EnumerationAwayFromDelta
import P.Periods.C.ComputableAbelianVarietyListings

namespace PeriodLatticeMain

open NumberField IntermediateField AbelianVarietyGalois PeriodLatticeRealization

theorem enumeration_away_of_bridge {L b} (h : IsPeriodEncodingEnumeration L b) : isEnumerationAwayFrom L b := by
  intro α _ δ d o
  have e {x} {A : AbelianVariety2 ℚ⟮α⟯} : QuotientRepresentation x A ↔ PeriodLatticeRealization.QuotientRepresentation x A.toAbelianVarietyData :=
    and_congr_right' (and_congr_right' tangent_realization_iff_enumeration)
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨toAbelianVariety6 A, good_reduction_away_iff_enumeration.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (good_reduction_away_iff_enumeration.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem enumeration_away_holds : enumerationAwayStatement := ⟨PeriodLatticeRealization.enumeration_away_holds.1, fun c =>
  (PeriodLatticeRealization.enumeration_away_holds.2 c).imp (fun k G b => (k G b).imp fun _ h => ⟨h.1, enumeration_away_of_bridge h.2⟩)
    fun k G => (k G).imp fun _ h => ⟨h.1, fun b => enumeration_away_of_bridge (h.2 b)⟩⟩

end PeriodLatticeMain
