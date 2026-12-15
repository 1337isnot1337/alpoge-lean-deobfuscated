/- Reading edition
Shows group isomorphisms induce isomorphisms in the bridged formalization and uses this to
transfer the irredundant enumeration statement from the parallel development.
-/

import P.Periods.C.ComputableListSelectionAndEncodings
import P.AdditionalResults.I.IrredundantEnumerationStatement
import P.AdditionalResults.E.EnumerationAwayFromDeltaTransfer

namespace PeriodLatticeMain

open CategoryTheory NumberField IntermediateField AbelianVarietyGalois PeriodLatticeRealization

theorem model_iso_of_group_iso {K : Ground2} {A B : AbelianVariety2 K} (f : A.toGrp ≅ B.toGrp) :
    Isomorphic2 A.toAbelianVarietyData B.toAbelianVarietyData :=
  ⟨(Grp.forget _).mapIso f, AddMonoidHom.mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    (fun P Q => MonObj.mul_comp P.hom Q.hom f.hom.hom.hom), fun _ => rfl⟩

theorem irredundant_of_period_enumeration {L b} (h : IsIrredundantPeriodEnumeration L b) : IsIrredundantEnumeration L b := by
  refine ⟨enumeration_away_of_bridge h.1, fun α _ δ d o => ?_⟩
  have e {x} {A : AbelianVariety2 ℚ⟮α⟯} : QuotientRepresentation x A ↔ PeriodLatticeRealization.QuotientRepresentation x A.toAbelianVarietyData :=
    and_congr_right' (and_congr_right' tangent_realization_iff_enumeration)
  exact (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)).imp fun k A B p q =>
      ⟨fun f => k _ _ (e.1 p) (e.1 q) (model_iso_of_group_iso f)⟩

theorem irredundant_enumeration_of_bridge (h : PeriodLatticeRealization.irredundantEnumerationStatement) : irredundantEnumerationStatement := fun c => (h c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, irredundant_of_period_enumeration h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => irredundant_of_period_enumeration (h.2 b)⟩

end PeriodLatticeMain
