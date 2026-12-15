/- Reading edition
Proves the graded translation statement by transferring linear independence, Galois
orthonormality and covolumes along a semilinear transport using the mean and degree
axioms.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.S.SemilinearMapSpanTransport

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module IntermediateField
open scoped NNReal

theorem graded_translation_holds : GradedTranslationSpaceOfValuationFacts := by
  intro hA L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB V V V
  have hD' := hA.degree L Ω t hB V' V' V'
  have hTSpec := hT.hFixed66
  have hconj := hT.conj
  have hIndJE : LinearIndependent Ω (j ∘ e) := SemilinearTransport.linear_independent_semilinear_image σ j hTSpec hT.ind
  have hExtendGalois : ∀ N' : FiniteIntermediateField L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 →
      IsGaloisEquivariantNormFamily N' ν e ∧ IsGaloisEquivariantNormFamily N' ν' (j ∘ e) := by
    intro N' hN' hG
    have hSigmaMem : ∀ x ∈ N.1, σ x ∈ N'.1 := fun x hx => SemilinearTransport.conj_mem_of_normal σ N'.1 (hN' hx)
    have hN : ∀ x ∈ N.1, (AlgEquiv.refl : Ω ≃ₐ[L⟮t⟯] Ω) x ∈ N'.1 := fun x hx => hN' hx
    refine ⟨fun γ b b' hbb' a => ?_, fun γ b b' hbb' a => ?_⟩
    · have h := hT.independentSections (SemilinearTransport.conjugateAlgEquiv AlgEquiv.refl N.1 N'.1 γ hN) b b' hbb' a
      simpa [SemilinearTransport.conjLinearEquiv_apply] using h
    · obtain ⟨c, hc⟩ := hM.move σ b
      obtain ⟨c', hc'⟩ := hM.move σ b'
      have hm : c.IsPullbackBy (SemilinearTransport.conjugateAlgEquiv σ N.1 N'.1 γ hSigmaMem) c' := fun x => by
        rw [hc', hbb', hc, SemilinearTransport.conjLinearEquiv_apply, AlgEquiv.apply_symm_apply]
      have h1 := SemilinearTransport.map_sum_symm_smul σ j hTSpec a e
      have h2 := SemilinearTransport.map_sum_symm_smul σ j hTSpec (fun i => γ (a i)) e
      simp only [Function.comp_apply]
      rw [← h1, ← h2, hconj b' c' hc', hconj b c hc, hT.independentSections _ c c' hm]
      simp [SemilinearTransport.conjLinearEquiv_apply]
  have hSpanProp : ∀ b : NormalizedPlace L t, HasOrthogonalBasis b.1 (ν' b) (.span Ω (Set.range (j ∘ e))) := by
    intro b
    obtain ⟨c, hc⟩ := hM.move σ b
    obtain ⟨s, f, hf, hon⟩ := hT.degreeSub.1 c
    exact ⟨s, j ∘ f, SemilinearTransport.span_comp_eq_of_span_eq σ j hTSpec hf,
      SemilinearTransport.orthonormal_semilinear_image σ j hTSpec hc (hconj b c hc) hon⟩
  have hSpanSpec : HasGaloisOrthonormalBasis ν' (.span Ω (Set.range (j ∘ e))) := by
    refine ⟨hSpanProp, ?_⟩
    obtain ⟨N', hN', -, hG⟩ := hM.level N ∅
    obtain ⟨-, -, -, a, ha0, ha⟩ := hD.basis ν r e hT.degreeSub hT.ind
    refine ⟨N', r, j ∘ e, rfl, (hExtendGalois N' hN' hG).2, σ a, by simpa using ha0, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hM.move σ b
    exact SemilinearTransport.orthonormal_semilinear_image σ j hTSpec hc (hconj b c hc) (ha c (by rw [hc]; exact hb))
  refine ⟨hIndJE, hSpanSpec, ?_, SemilinearTransport.mem_span_iff_semilinear_image_mem_span σ j hTSpec e, ?_, hExtendGalois⟩
  · obtain ⟨hs, hBasisSpan, -, -⟩ := hD.basis ν r e hT.degreeSub hT.ind
    obtain ⟨-, hBasisSpanJ, -, -⟩ := hD'.basis ν' r (j ∘ e) hSpanSpec hIndJE
    rw [hBasisSpan, hBasisSpanJ]
    refine (hM.inv σ _ _ hs fun b b' hbb' => ?_).2
    rw [SemilinearTransport.volume_comp_eq σ j hTSpec (hconj b b' hbb') e]
  · intro v hv hvAux
    have hs := (hD.line ν _ v hT.degreeSub hv hvAux).1
    exact (hM.inv σ _ (fun b => size2 (ν' b (j v))) hs fun b b' hbb' => by rw [hconj b b' hbb' v]).2

end ArithmeticCore.ValuedFunctionFields.Pair
