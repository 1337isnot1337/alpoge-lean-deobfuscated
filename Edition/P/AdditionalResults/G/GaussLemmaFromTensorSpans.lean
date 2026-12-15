/- Reading edition
Derives a Gauss lemma statement for a norm on valued field extensions by combining a
twisted tensor addition and span hypothesis with a valuation extension hypothesis.
-/

import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent
import P.AdditionalResults.V.ValuationExtensionAcrossDisjointFields

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.DerivationSpaceInvariance
open IntermediateField GT BoundContext Set MvPolynomial

theorem gauss_norm_mul (toTensor2 : UniformBounds2.BaseChangeProperties2) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) : UniformBounds2.gaussLemmaStatement := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j hj fF ge fr τ σ _ _ _ _ valSub u i z hz un tb
  obtain ⟨base, hBase, -, -, -, hSpec⟩ := dvr_of_transcendence_center k F fF τ valSub u i hz
  let _ : Algebra k valSub := ((algebraMap k F).codRestrict valSub base.2).toAlgebra
  obtain ⟨L', _, _, _, _, j', fr'⟩ := toTensor2.2 k K hj (IsLocalRing.ResidueField valSub)
  obtain ⟨O, hc, hP, hs⟩ := valuation_sum_eq_of_linearIndependent j j' valSub (fun _ => rfl) ⟨IsLocalRing.residue valSub, fun _ => rfl⟩
    (fun a h => (IsLocalRing.residue_eq_zero_iff a).2 ((valSub.valuation_lt_one_iff a).2 h))
    (toTensor2.1 k F L K j hj ge fr).2.1 (toTensor2.1 k _ L' K j' hj ge fr').2.1
  have E : valSub.valuation.IsEquiv (O.valuation.comap (algebraMap F L)) := Valuation.isEquiv_of_val_le_one (by
    intro x
    rw [valSub.valuation_le_one_iff, Valuation.comap_apply, O.valuation_le_one_iff, ← hc]
    rfl)
  have le : ∀ a b, valSub.valuation a ≤ valSub.valuation b ↔ O.valuation (algebraMap F L a) ≤ O.valuation (algebraMap F L b) := E
  have lt : ∀ a, valSub.valuation a < 1 ↔ O.valuation (algebraMap F L a) < 1 := fun a => by
    simpa only [map_one] using lt_iff_lt_of_le_iff_le (le 1 a)
  have hAdjoinVal : ∀ p ∈ Algebra.adjoin F (range j), ∃ a, O.valuation p = O.valuation (algebraMap F L a) := fun p hp => by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_basis_of_mem_adjoin j hp)
    obtain ⟨a, -, e, -⟩ := hs _ c.support c _ (Module.Basis.ofVectorSpace k K).linearIndependent
    exact ⟨a, e⟩
  refine ⟨O, hc, ⟨isTranscendenceBasis_sum_elim hz.1 (ValuationDescent2.vertexProduct fr.1 fr.2 tb), (lt _).1 hz.2.1, fun P P0 hP2 => ?_⟩,
    ⟨(map_ne_zero _).2 un.1, (lt _).1 un.2.1, fun x hx => ?_⟩, fun ι _ a f hf => ?_⟩
  · have w := (hSpec (IsLocalRing.ResidueField valSub) (IsLocalRing.residue valSub) (fun n => IsLocalRing.residue valSub ⟨u n.1, hBase _⟩)
      IsLocalRing.residue_surjective inferInstance (fun c => ⟨base.2 c, rfl⟩) fun n => ⟨hBase _, rfl⟩).2
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Sum.map (Subtype.val : {n // n ≠ i} → τ) (id : σ → σ))
      (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩) (by
        rintro (n | n) m
        · exact ⟨.inl ⟨n, fun e => hP2 (e ▸ m)⟩, rfl⟩
        · exact ⟨.inr n, rfl⟩)
    have := hP {n // n ≠ i} σ (fun n => ⟨u n.1, hBase _⟩) z Q fun h => P0 (by
      rw [algebraicIndependent_iff.1 (isTranscendenceBasis_sum_elim w (ValuationDescent2.vertexProduct fr'.1 fr'.2 tb)).1 Q h, map_zero])
    rw [aeval_rename, Sum.elim_comp_map]
    exact this
  · obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (mem_top (x := x)))
    obtain ⟨a, haVal⟩ := hAdjoinVal p hp
    obtain ⟨b, hbVal⟩ := hAdjoinVal q hq
    have e : O.valuation (p / q) = O.valuation (algebraMap F L (a / b)) := by rw [map_div₀, map_div₀, map_div₀, haVal, hbVal]
    rw [e] at hx ⊢
    exact (le _ _).1 (un.2.2 _ ((lt _).2 hx))
  · obtain ⟨a₀, h0, e, m⟩ := hs ι Finset.univ a f hf
    rw [e]
    refine le_antisymm ?_ (Finset.sup_le m)
    rcases h0 with rfl | ⟨l, rfl⟩
    · rw [map_zero, map_zero]; exact zero_le
    · exact valuation_le_maxValuation O (algebraMap F L ∘ a) l

end UniformBounds2.DerivationSpaceInvariance
