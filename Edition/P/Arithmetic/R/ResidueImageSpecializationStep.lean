/- Reading edition
Proves the specialization step by taking the residue of the mean value data attached to
the chosen transcendental element and verifying the required coefficient identities.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem separable_specialization_of_inputs : SeparableSpecializationOfInputs := by
  intro cl hA hm hF L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨(hA.mean L Ω t ht).residue b, fun n v => ?_⟩
  have hz : ∀ v, X.D (M.z v) ^ n ≠ 0 := fun v => zpow_ne_zero _ (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  have fin : Module.Finite Ω (X.R n 0) := cl.finiteDim Ω F _
  have hV := hM.toIsReductionModel
  have hSmulCompat : ∀ (c : Ω) q, M.differentialNorm X n v (c • q) = b.1 c * M.differentialNorm X n v q := fun c q => by
    rw [GaussianRayAgreement.differentialNorm, smul_div_assoc, hV.val_smul3]
    rfl
  have lin : ∀ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.differentialNorm X n v (e l) ≤ 1) →
      (∀ l, b.1 (c l - algebraMap L Ω (c' l)) < 1) →
        M.reduceQuotientByDerivPow X n (∑ l, c l • e l) v = ∑ l, c' l • M.reduceQuotientByDerivPow X n (e l) v := by
    intro r e c c' he hc
    have hc1 : ∀ l, M.v v (algebraMap Ω F (c l)) ≤ 1 := fun l => by
      rw [hM.ext, ← sub_add_cancel (c l) (algebraMap L Ω (c' l))]
      exact (Valuation.map_add _ _ _).trans (max_le (hc l).le (b.valuation_algebra_map_le_one12 _))
    simp only [GaussianRayAgreement.reduceQuotientByDerivPow, Finset.sum_div, Algebra.smul_def, mul_div_assoc]
    rw [(hV.red_sum _ _ fun l _ => ?_).1]
    · exact Finset.sum_congr rfl fun l _ => by
        rw [hM.addLe _ _ _ (hc1 l) (he l), hV.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 _) (hc l)]
    · rw [map_mul]
      exact mul_le_one' (hc1 l) (he l)
  refine ⟨?_, hSmulCompat, fun q hq => (hV.val_eq_one_iff_reduce_ne_zero hq).symm, fun hn => ?_, fun r e => ⟨fun on => ?_, lin r e⟩⟩
  · have := hM.dim (Pi.single v (X.D (M.z v) ^ n)⁻¹) _ (by simpa using hz v) fin
    convert this using 1
    funext q
    refine le_antisymm ?_ (Finset.sup_le fun i _ => ?_)
    · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ v))
      simp only [Pi.single_eq_same, GaussianRayAgreement.differentialNorm, div_eq_mul_inv, le_refl]
    · by_cases h : i = v
      · subst h
        simp only [Pi.single_eq_same, GaussianRayAgreement.differentialNorm, div_eq_mul_inv, le_refl]
      · simp [h]
  · have can := (hF L Ω F t ht hg X b S M hM).2.2.2.1 n hn
    refine ⟨?_, fun q hq => can q hq ▸ Finset.le_sup (f := fun i => M.differentialNorm X n i q) (Finset.mem_univ v)⟩
    obtain ⟨r, e, he, on⟩ := hM.dim (fun i => (X.D (M.z i) ^ n)⁻¹) _
      (fun h => inv_ne_zero (hz v) (congrFun h v)) fin
    refine ⟨r, e, he, fun x => ?_⟩
    rw [can _ (sum_mem fun l _ => Submodule.smul_mem _ _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)), ← on x]
    simp only [GaussianRayAgreement.differentialNorm, div_eq_mul_inv]
  · rw [Fintype.linearIndependent_iff]
    intro g hg l
    by_contra hl
    rw [← lin r e (fun l => algebraMap L Ω (g l)) g (fun l => (norm_frame_eq_one on l).le) (fun l => by simp)] at hg
    have h1 : M.differentialNorm X n v (∑ l, algebraMap L Ω (g l) • e l) ≤ 1 := by
      rw [on]
      exact Finset.sup_le fun l _ => b.valuation_algebra_map_le_one12 _
    have h2 := valuation_coeff_le_norm_sum2 on (fun l => algebraMap L Ω (g l)) l
    rw [b.valuation_algebra_map_eq_one15 hl] at h2
    exact (hV.val_eq_one_iff_reduce_ne_zero h1).1 (le_antisymm h1 h2) hg

end ArithmeticCore.ValuedFunctionFields.riemannRoch
