/- Reading edition
Constructs a primitive encoding of algebraic numbers with computable addition and
multiplication and combines soundness, completeness, and search hypotheses to derive the
stated conclusion.
-/

import P.Periods.T.ThetaCertificateSearchCriteria
import P.AdditionalResults.C.ComputablePresentationOfAlgebraicNumbers

namespace PeriodLatticeRealization

open AbelianVarietyGalois

theorem exists_computable_algebraic_encoding : ∃ _ : Primcodable AlgNumbers, fieldOpsComputable :=
  have ⟨i, h, _⟩ := Computable2.exists_computable_presentation_algebraic_numbers
  ⟨i, h.add, h.mul⟩

theorem bound_of_soundness_completeness [Primcodable AlgNumbers] (field : fieldOpsComputable) {β : ℕ → ℕ} (hβ : Computable β)
    (sound : CertificateSoundness2) (complete : HasComputableCertificateBound β) (search : HasComputableEncodingSearch) : abelianVarietyEnumeration β := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := search field
  refine ⟨fun x => (List.range (β x.2 + 1)).flatMap fun g => R (x, g, H x.2), Computable2.tailComplementSum.list_flat_map
    (Computable2.tailComplementSum.computable_list_range4 (Computable2.tailComplementSum.add (hβ.comp .snd) (.const 1))) (h := fun (x : AlgNumbers × ℕ) g => R (x, g, H x.2))
    (hR.comp (Computable.fst.pair (Computable.snd.pair (hH.comp (Computable.snd.comp .fst))))),
    fun α n _ h₂ deg hCond => ⟨fun x hx => ?_, fun A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, certificate_valid⟩ := (search α n g (H n)).1 x hx
    obtain ⟨A, good, hValid13⟩ := sound g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, certificate_valid A hValid13⟩
  · obtain ⟨k, m, c, valid, small, hValid13⟩ := complete _ n A h₂ deg hCond good
    obtain ⟨x, hx, certificate_valid⟩ := (search α n _ (H n)).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, certificate_valid A hValid13⟩

end PeriodLatticeRealization
