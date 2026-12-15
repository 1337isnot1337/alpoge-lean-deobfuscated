/- Reading edition
Constructs residue-based functionals from an averaging operator over the given data,
yielding the target statement under the curve and phase hypotheses.
-/

import P.Arithmetic.D.DivisorPushforwardToNodalComponents
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem mean_residue_existence : ReductionCompatStep := by
  intro cl ad hAux hAuxTwo L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨fun c => ⟨(ad.mean L Ω t ht).residue b c, fun ⟨_, h⟩ => h.le⟩, fun _ _ _ => LocalCondition2.unique2,
    fun _ _ _ _ h h' => ⟨h.add h', h.mul h'⟩, fun _ _ _ _ => valuation_le_one_and_reduction_smul hM, fun i f g n hf hg => ?_,
    fun i _ s f h => (hM.toIsReductionModel.red_sum s f h).symm, fun β n q => ?_, push_add M, push_single M, fun D₀ => ?_⟩
  · rw [hM.addLe i _ _ hf (by simp [hg]), hM.toIsReductionModel.red_zpow hg]
  · obtain ⟨h1, -, h0⟩ := hAux.vertex L Ω F t ht X b S M hM.pre β.1
    have h2 := (h1 _ (hM.par β).1.2.1 fun c hc => by
      have := (hM.par β).2.1
      by_cases c0 : c = 0
      · simp [hc, c0, β.2.valuation_order_zero] at this
      · simp [hc, cl.valZero L _ β.2 c c0] at this).2
    have h3 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) = 1 := by
      rw [map_div₀, h2, div_self (by simpa using h0)]
    have h4 : q / X.D (M.par β) ^ n = q / X.D (M.z β.1) ^ n / (X.D (M.par β) / X.D (M.z β.1)) ^ n := by
      rw [div_zpow, div_div_div_cancel_right₀ (zpow_ne_zero _ h0)]
    have h5 := (hAuxTwo L Ω F t ht hg X b S M hM).1 β.1 _ (hM.par β).1.2.1
    rw [GaussianRayAgreement.reduceQuotientByDerivPow, zpow_one] at h5
    rw [h4]
    refine ⟨by rw [map_div₀, map_zpow₀, h3, one_zpow, div_one, GaussianRayAgreement.differentialNorm], fun hq => ?_⟩
    rw [hM.toIsReductionModel.red_div hq (by rw [map_zpow₀, h3, one_zpow]), hM.toIsReductionModel.red_zpow h3, h5]
    rfl
  · have : ∀ i, ∃ x, (M.sp x).1 = i ∧ M.sp x ∉ S.nodeSupport2 ∧ x ∉ D₀ := fun i => by
      obtain ⟨P, hP, hP'⟩ := (S.infinite_unbranched_places cl.liftExt i).exists_notMem_finite
        ((D₀.image M.sp).finite_toSet.preimage (sigma_mk_injective (β := fun i => Place5 L (S.K i)) (i := i)).injOn)
      obtain ⟨x, hx⟩ := hM.exists_gauss_norm_eq_weighted_coeff ⟨i, P⟩
      have hx : M.sp x = ⟨i, P⟩ := hx.elim id fun h => h.trans (S.not_mem_branches_iff.1 hP)
      exact ⟨x, by rw [hx], hx ▸ hP, fun h => hP' (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, h, hx⟩))⟩
    choose y h1 h2 h3 using this
    refine ⟨Finset.univ.image y, ⟨?_, by simpa using h2, fun i => ⟨y i, by simp, h1 i⟩⟩,
      Finset.disjoint_right.2 (by simpa using h3)⟩
    intro x hx x' hx' h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [← h1 i, h, h1 j]

end ArithmeticCore.ValuedFunctionFields.Conjugation
