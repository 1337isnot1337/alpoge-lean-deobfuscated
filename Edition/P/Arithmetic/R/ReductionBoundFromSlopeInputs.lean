/- Reading edition
Assembles several reduction, slope and valuation hypotheses on a frame over a
transcendental extension to bound sections of a reduction against a given weight β, under
cautious undefined predicates.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem reduction_bound_of_slope_inputs : GenusZeroLeadStep := by
  intro hm hS hE hV hR hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs c y hc hgm hy
  have hl := (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  obtain ⟨l1, hl1Prop, hl1Aux, exists_chart_instance_of_unit, hReductionSpec2⟩ := red a β.1
  obtain ⟨redBound, -, -, exists_extension_along_map, hRedLast⟩ := red a' β.1
  obtain ⟨-, hSchemeBound, -⟩ := red (a + a' + i) β.1
  have hbc : b.1 c ≠ 0 := by simpa using hc
  have hValCrit : M.differentialNorm X (a + a' + i) β.1 (jetMap X.D i s) = b.1 c := by rw [hgm, hSchemeBound, hy, mul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hbc (by simpa [GaussianRayAgreement.differentialNorm] using hValCrit.symm)
  obtain ⟨r, r', f, f', γ, c₀, hf, hf', on, hfPrimeOn, hc₀, hsum, hγ, ⟨l₀, hlZero, h₀⟩, hRest⟩ :=
    hS Ω F F b.1 _ _ _ _ _ _ (exists_chart_instance_of_unit (by omega)).1 l1 (exists_extension_along_map (by omega)).1 redBound (exists_chart_instance_of_unit (by omega)).2 (exists_extension_along_map (by omega)).2
      s hs.1 hs0
  have hμ : b.1 c₀ ≠ 0 := by simpa using hc₀
  rw [← Fintype.sum_prod_type' (f := fun l l' => (γ l l' • f l) ⊗ₜ[Ω] f' l')] at hsum
  have hSumMem : ∑ p : Fin r × Fin r', (γ p.1 p.2 • f p.1) ⊗ₜ[Ω] f' p.2 ∈ jetFiltration X.D i :=
    (Submodule.smul_mem_iff _ hc₀).1 (hsum ▸ hs.2)
  have hTermLe : ∀ p : Fin r × Fin r', M.differentialNorm X a β.1 (γ p.1 p.2 • f p.1) ≤ 1 := fun p => (norm_smul_frame_eq on _ _).le.trans (hγ _ _)
  have hfPrimeLe : ∀ p : Fin r × Fin r', M.differentialNorm X a' β.1 (f' p.2) ≤ 1 := fun p => (norm_frame_eq_one hfPrimeOn _).le
  obtain ⟨v1, v2⟩ := hV L Ω F t ht hg X b S M hM a a' i β.1
  have up : b.1 c ≤ b.1 c₀ := by
    rw [← hValCrit, hsum, map_smul, hSchemeBound]
    exact mul_le_of_le_one_right' (v1 _ (sum_mem fun p _ => tmul_mem_sums (hTermLe p) (hfPrimeLe p)) hSumMem)
  obtain ⟨E, hEProp, hEBound2⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a (b.1 c₀) (by omega) hμ
  obtain ⟨E', hEPrimeProp, hEPrimeBound⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a' (b.1 c₀) (by omega) hμ
  choose g hg' using fun p : Fin r × Fin r' => res _ (hγ p.1 p.2)
  have hrf : ∀ p : Fin r × Fin r', M.reduceQuotientByDerivPow X a (γ p.1 p.2 • f p.1) β.1 = g p • M.reduceQuotientByDerivPow X a (f p.1) β.1 := fun p => by
    simpa using (hReductionSpec2 1 fun _ => f p.1).2 (fun _ => γ p.1 p.2) (fun _ => g p) (fun _ => (norm_frame_eq_one on _).le)
      fun _ => hg' p
  have key := hE L (S.K β.1) (S.X β.1) h1 E E' i _ ⟨sum_mem fun p _ => ?_, v2 _ _ _ hTermLe hfPrimeLe hSumMem⟩ fun h0 => ?_
  · have hWeightSum : (4 * i : ℝ) ≤ E.indexWeight + E'.indexWeight := by exact_mod_cast key
    have hBoundAux := neg_log_antitone_of_ne_zero hbc up
    have hMulLe := mul_le_mul_of_nonneg_right hWeightSum hl.le
    nlinarith
  · by_cases h : b.1 (γ p.1 p.2) = 1
    · rw [hrf]
      exact tmul_mem_box (Submodule.smul_mem _ _ (hEBound2 _ (hf _) (norm_frame_eq_one on _) (hRest _ _ h).1))
        (hEPrimeBound _ (hf' _) (norm_frame_eq_one hfPrimeOn _) (hRest _ _ h).2)
    · have : M.reduceQuotientByDerivPow X a (γ p.1 p.2 • f p.1) β.1 = 0 := by
        by_contra h'
        exact h ((norm_smul_frame_eq on _ _).symm.trans ((hl1Aux _ (hTermLe p)).1 h'))
      rw [this, zero_tmul]
      exact Submodule.zero_mem _
  · have ind := ((hReductionSpec2 r f).1 on).tmul_of_isDomain ((hRedLast r' f').1 hfPrimeOn)
    simp only [hrf, ← smul_tmul'] at h0
    have := Fintype.linearIndependent_iff.1 ind g h0 (l₀, hlZero)
    exact (hl1Aux _ (hTermLe (l₀, hlZero))).2 ((norm_smul_frame_eq on _ _).trans h₀) (by rw [hrf, this, zero_smul])

end ArithmeticCore.ValuedFunctionFields.riemannRoch
