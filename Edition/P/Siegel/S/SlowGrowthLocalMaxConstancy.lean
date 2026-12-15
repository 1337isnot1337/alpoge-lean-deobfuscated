/- Reading edition
Proves that a function locally a maximum of finitely many subharmonic functions, growing
slower than logarithmically near finitely many punctures and at infinity, is constant, by
perturbing with an auxiliary strictly subharmonic function.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticUniformization

private def LocalSubharmonicMax (S : Finset ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ laplacian2 f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t

private def logPotential (S : Finset ℂ) (c z : ℂ) : ℝ :=
  ∑ a ∈ S, Real.log ‖z - a‖ - ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹

private lemma continuousAt_of_localMax {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : LocalSubharmonicMax S ψ) {t0 : ℂ} (ht0NotMem2 : t0 ∉ S) : ContinuousAt ψ t0 := by
  obtain ⟨r, hr, 𝓕, hfin, hbound, hLocalFamily⟩ := hloc t0 ht0NotMem2
  obtain ⟨witnessPoint, hWitnessMem, -⟩ := hLocalFamily t0 (mem_ball_self hr)
  have hNonempty : hfin.toFinset.Nonempty := ⟨witnessPoint, hfin.mem_toFinset.2 hWitnessMem⟩
  have heq : (fun t => hfin.toFinset.sup' hNonempty fun f => f t) =ᶠ[𝓝 t0] ψ := by
    filter_upwards [ball_mem_nhds t0 hr] with t ht
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun f hf => (hbound f (hfin.mem_toFinset.1 hf) t ht).2.2
    · obtain ⟨f, hf, hft⟩ := hLocalFamily t ht
      rw [← hft]
      exact Finset.le_sup' (fun g : ℂ → ℝ => g t) (hfin.mem_toFinset.2 hf)
  refine ContinuousAt.congr ?_ heq
  exact ContinuousAt.finset_sup'_apply hNonempty fun f hf =>
    (hbound f (hfin.mem_toFinset.1 hf) t0 (mem_ball_self hr)).1.continuousAt

private lemma not_isLocalMax_perturbed (hAnalyticInput4 : LaplacianBasicFacts) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : LocalSubharmonicMax S ψ) {G : ℂ → ℝ} {z : ℂ} (hz : z ∉ S) (hG : AnalyticAt ℝ G z)
    (hLapPos : 0 < laplacian2 G z) {ε : ℝ} (hε : 0 < ε) : ¬ IsLocalMax (fun w => ψ w + ε * G w) z := by
  intro hEventually12
  obtain ⟨r, hr, 𝓕, -, hbound, hLocalFamily⟩ := hloc z hz
  obtain ⟨f, hf, hfz⟩ := hLocalFamily z (mem_ball_self hr)
  obtain ⟨hBoundSpec, hPointBound7, -⟩ := hbound f hf z (mem_ball_self hr)
  have hLocalMax2 : IsLocalMax (fun w => f w + ε * G w) z := by
    filter_upwards [hEventually12, ball_mem_nhds z hr] with w hw hwb
    have hfw := (hbound f hf w hwb).2.2
    have hw' : ψ w + ε * G w ≤ ψ z + ε * G z := hw
    show f w + ε * G w ≤ f z + ε * G z
    rw [hfz]
    linarith
  have hsum : AnalyticAt ℝ (fun w => f w + ε * G w) z := hBoundSpec.add (analyticAt_const.mul hG)
  have hneg := hAnalyticInput4.1 (fun w => f w + ε * G w) z hsum hLocalMax2
  rw [hAnalyticInput4.2.1 f G ε z hBoundSpec hG] at hneg
  nlinarith [mul_pos hε hLapPos]

private lemma auxiliary_laplacian_pos (hAnalyticInput4 : LaplacianBasicFacts) {S : Finset ℂ} {c z : ℂ} (hzNotMem2 : z ∉ S)
    (hzNe6 : z ≠ c) : AnalyticAt ℝ (logPotential S c) z ∧ 0 < laplacian2 (logPotential S c) z := by
  obtain ⟨-, hSecondSpec2, hLogEventually⟩ := hAnalyticInput4
  have hsum : ∀ T : Finset ℂ, z ∉ T →
      AnalyticAt ℝ (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z ∧
        laplacian2 (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨analyticAt_const, by simp [laplacian2]⟩
    | insert a T ha ih =>
      intro hz
      have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have hzNotMemT : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨hT, hIndAux⟩ := ih hzNotMemT
      obtain ⟨hFirstSpec, hSecondSpec, -, -⟩ := hLogEventually a z hza
      have hSplit21 : (fun w => ∑ b ∈ insert a T, Real.log ‖w - b‖) =
          fun w => Real.log ‖w - a‖ + 1 * ∑ b ∈ T, Real.log ‖w - b‖ := by
        funext w
        rw [Finset.sum_insert ha, one_mul]
      rw [hSplit21]
      refine ⟨hFirstSpec.add (analyticAt_const.mul hT), ?_⟩
      rw [hSecondSpec2 _ _ _ _ hFirstSpec hT, hSecondSpec, hIndAux]
      ring
  obtain ⟨hS1, hS2⟩ := hsum S hzNotMem2
  obtain ⟨hc1, hCont, hi1, hFourthSpec⟩ := hLogEventually c z hzNe6
  have hmid : AnalyticAt ℝ (fun w => ∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) z := hS1.add (analyticAt_const.mul hc1)
  have hSplit21 : logPotential S c = fun w => (∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) + 1 * (‖w - c‖ ^ 2)⁻¹ := by
    funext w
    simp only [logPotential]
    ring
  rw [hSplit21]
  refine ⟨hmid.add (analyticAt_const.mul hi1), ?_⟩
  rw [hSecondSpec2 _ _ _ _ hmid hi1, hSecondSpec2 _ _ _ _ hS1 hc1, hS2, hCont]
  linarith

private lemma perturbed_lt_near_puncture {S : Finset ℂ} {ψ : ℂ → ℝ} {c : ℂ} (hc : c ∉ S)
    (hPoleGrowth : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) {a : ℂ} (ha : a ∈ S) : ∀ᶠ z in 𝓝[≠] a, ψ z + ε * logPotential S c z < M := by
  classical
  set H : ℂ → ℝ := fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖ -
    ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹ with hH
  have hsplit : ∀ z, logPotential S c z = Real.log ‖z - a‖ + H z := by
    intro z
    simp only [logPotential, hH, ← Finset.add_sum_erase S (fun b => Real.log ‖z - b‖) ha]
    ring
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hnorm : ∀ b : ℂ, ContinuousAt (fun z : ℂ => ‖z - b‖) a := fun b =>
    (continuous_id.sub continuous_const).norm.continuousAt
  have hsum : ContinuousAt (fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖) a := by
    refine tendsto_finsetSum _ fun b hb => ?_
    exact (hnorm b).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
  have hnc : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac)
  have hContinuousH : ContinuousAt H a :=
    (hsum.sub (continuousAt_const.mul ((hnorm c).log hnc))).add
      (((hnorm c).pow 2).inv₀ (pow_ne_zero 2 hnc))
  have hB : ∀ᶠ z in 𝓝[≠] a, H z < H a + 1 :=
    nhdsWithin_le_nhds (hContinuousH.eventually (Iio_mem_nhds (lt_add_one (H a))))
  have hψ := hPoleGrowth a ha (ε / 2) (half_pos hε)
  have hLogEventually : ∀ᶠ z in 𝓝[≠] a, Real.log ‖z - a‖ < 2 * (M - ε * (H a + 1)) / ε :=
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a)).eventually_lt_atBot _
  filter_upwards [hB, hψ, hLogEventually] with z hHLt hz2 hz3
  rw [hsplit]
  have h1 : ε * H z < ε * (H a + 1) := mul_lt_mul_of_pos_left hHLt hε
  have h2 : Real.log ‖z - a‖ * ε < 2 * (M - ε * (H a + 1)) := (lt_div_iff₀ hε).mp hz3
  nlinarith

private lemma perturbed_lt_at_infinity {S : Finset ℂ} {ψ : ℂ → ℝ} (c : ℂ)
    (hGrowthInf : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) : ∀ᶠ z in Bornology.cobounded ℂ, ψ z + ε * logPotential S c z < M := by
  have hnorm := tendsto_norm_cobounded_atTop (E := ℂ)
  have hLogEventually : Tendsto (fun z : ℂ => Real.log ‖z‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp hnorm
  set C : ℝ := (2 * (S.card : ℝ) + 1) * Real.log 2 + 1 with hC
  filter_upwards [hGrowthInf (ε / 2) (half_pos hε),
    hnorm.eventually_ge_atTop (∑ a ∈ S, ‖a‖ + 2 * ‖c‖ + 2),
    hLogEventually.eventually_gt_atTop (2 * (ε * C - M) / ε)] with z hψ hR hL
  have hNormSumNonneg : 0 ≤ ∑ a ∈ S, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have hLogTwoNorm : Real.log (2 * ‖z‖) = Real.log 2 + Real.log ‖z‖ :=
    Real.log_mul two_ne_zero hz.ne'
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ (S.card : ℝ) * (Real.log 2 + Real.log ‖z‖) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : ‖a‖ ≤ ∑ b ∈ S, ‖b‖ :=
      Finset.single_le_sum (f := fun b => ‖b‖) (fun b _ => norm_nonneg b) ha
    have hNormSubLe : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    have hNormSubLeAdd : ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
    rw [← hLogTwoNorm]
    exact Real.log_le_log (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c])
  have hzNe6 : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
  have hLogLower : Real.log ‖z‖ - Real.log 2 ≤ Real.log ‖z - c‖ := by
    rw [← Real.log_div hz.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have hinv : (‖z - c‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
  have hMulLe := mul_le_mul_of_nonneg_left hLogLower hcard
  have hWeightLe : logPotential S c z ≤ -Real.log ‖z‖ + C := by
    unfold logPotential
    rw [hC]
    nlinarith
  have hL' : 2 * (ε * C - M) < Real.log ‖z‖ * ε := (div_lt_iff₀ hε).1 hL
  nlinarith [mul_le_mul_of_nonneg_left hWeightLe hε.le]

private lemma exists_circle_point_ge (hAnalyticInput4 : LaplacianBasicFacts) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : LocalSubharmonicMax S ψ)
    (hPoleGrowth : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (hGrowthInf : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {c : ℂ} (hc : c ∉ S) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) {t : ℂ} (ht : t ∉ S)
    (htc : r ≤ ‖t - c‖) :
    ∃ z, ‖z - c‖ = r ∧ ψ t + ε * logPotential S c t ≤ ψ z + ε * logPotential S c z := by
  classical
  set Φ : ℂ → ℝ := fun w => ψ w + ε * logPotential S c w
  set M := Φ t
  have hδ : ∀ a, ∃ δ > 0, a ∈ S → ∀ z, z ≠ a → ‖z - a‖ < δ → Φ z < M := by
    intro a
    by_cases ha : a ∈ S
    · have h := perturbed_lt_near_puncture hc hPoleGrowth hε M ha
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, h⟩ := h
      refine ⟨δ, hδ, fun _ z hza hz => h ?_ hza⟩
      rwa [dist_eq_norm]
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ hDeltaPos2 hδ using hδ
  obtain ⟨radius, -, hFarBound⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (perturbed_lt_at_infinity c hGrowthInf hε M)
  have hNormLe : ∀ z, M ≤ Φ z → ‖z‖ ≤ radius := by
    intro z hz
    by_contra h
    refine (hFarBound ?_).not_ge hz
    simpa [mem_closedBall, dist_zero_right] using h
  have hDistGe : ∀ z, M ≤ Φ z → ∀ a ∈ S, z ≠ a → δ a ≤ ‖z - a‖ := by
    intro z hz a ha hza
    by_contra h
    exact (hδ a ha z hza (not_le.1 h)).not_ge hz
  set K : Set ℂ := closedBall (0 : ℂ) (radius + 1) ∩ {z | r ≤ ‖z - c‖} ∩
    ⋂ a ∈ S, {z | δ a / 2 ≤ ‖z - a‖} with hK
  have hMemK : ∀ z, z ∈ K ↔ ‖z‖ ≤ radius + 1 ∧ r ≤ ‖z - c‖ ∧ ∀ a ∈ S, δ a / 2 ≤ ‖z - a‖ := by
    intro z
    simp only [hK, Set.mem_inter_iff, Set.mem_iInter₂, mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, and_assoc]
  have hNotInS : ∀ z ∈ K, z ∉ S ∧ z ≠ c := by
    intro z hz
    obtain ⟨-, hzNe6, hza⟩ := (hMemK z).1 hz
    refine ⟨fun hzNotMem2 => ?_, fun hzLeS2 => ?_⟩
    · have h := hza z hzNotMem2
      rw [sub_self, norm_zero] at h
      linarith [hDeltaPos2 z]
    · rw [hzLeS2, sub_self, norm_zero] at hzNe6
      linarith
  have htMemK : t ∈ K := by
    refine (hMemK t).2 ⟨by linarith [hNormLe t le_rfl], htc, fun a ha => ?_⟩
    have h := hDistGe t le_rfl a ha (fun h => ht (h ▸ ha))
    linarith [hDeltaPos2 a]
  have hCompact : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (radius + 1)).of_isClosed_subset ?_
      (fun z hz => hz.1.1)
    exact (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn Φ K := by
    intro z hz
    obtain ⟨hzNotMem2, hzNe6⟩ := hNotInS z hz
    exact ((continuousAt_of_localMax hloc hzNotMem2).add (continuousAt_const.mul
      (auxiliary_laplacian_pos hAnalyticInput4 hzNotMem2 hzNe6).1.continuousAt)).continuousWithinAt
  obtain ⟨z, hzMemK, hMaxOn⟩ := hCompact.exists_isMaxOn ⟨t, htMemK⟩ hcont
  have hMLe : M ≤ Φ z := isMaxOn_iff.1 hMaxOn t htMemK
  obtain ⟨hzNotMem2, hzNe6⟩ := hNotInS z hzMemK
  obtain ⟨-, hDistR, -⟩ := (hMemK z).1 hzMemK
  refine ⟨z, ?_, hMLe⟩
  rcases hDistR.eq_or_lt with h | h
  · exact h.symm
  exfalso
  set V : Set ℂ := ball (0 : ℂ) (radius + 1) ∩ {w | r < ‖w - c‖} ∩
    ⋂ a ∈ S, {w | δ a / 2 < ‖w - a‖} with hV
  have hVopen : IsOpen V :=
    (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop))
  have hzV : z ∈ V := by
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    refine ⟨⟨by linarith [hNormLe z hMLe], h⟩, fun a ha => ?_⟩
    have h' := hDistGe z hMLe a ha (fun hza => hzNotMem2 (hza ▸ ha))
    linarith [hDeltaPos2 a]
  have hVK : V ⊆ K := by
    intro w hw
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right,
      Set.mem_ofPred_eq] at hw
    exact (hMemK w).2 ⟨hw.1.1.le, hw.1.2.le, fun a ha => (hw.2 a ha).le⟩
  have hLocalMax : IsLocalMax Φ z :=
    hMaxOn.isLocalMax (Filter.mem_of_superset (hVopen.mem_nhds hzV) hVK)
  have hG := auxiliary_laplacian_pos hAnalyticInput4 hzNotMem2 hzNe6
  exact not_isLocalMax_perturbed hAnalyticInput4 hloc hzNotMem2 hG.1 hG.2 hε hLocalMax

private lemma auxiliary_le_on_circle {S : Finset ℂ} {c z : ℂ} {r : ℝ} (hz : ‖z - c‖ = r) :
    logPotential S c z ≤ ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ := by
  unfold logPotential
  rw [hz]
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ ∑ a ∈ S, (r + ‖c - a‖) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc Real.log ‖z - a‖ ≤ ‖z - a‖ := Real.log_le_self (norm_nonneg _)
      _ ≤ ‖z - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub z c a
      _ = r + ‖c - a‖ := by rw [hz]
  linarith

private lemma le_value_at_center (hAnalyticInput4 : LaplacianBasicFacts) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : LocalSubharmonicMax S ψ)
    (hPoleGrowth : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (hGrowthInf : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {t c : ℂ} (ht : t ∉ S) (hc : c ∉ S) : ψ t ≤ ψ c := by
  by_cases htc : t = c
  · rw [htc]
  have hdist : 0 < ‖t - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htc)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨delta, hr0, hball⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_of_localMax hloc hc) (η / 2) (by positivity)
  obtain ⟨r, hrDef⟩ : ∃ r, r = min (delta / 2) (‖t - c‖ / 2) := ⟨_, rfl⟩
  have hr : 0 < r := hrDef ▸ lt_min (by positivity) (by positivity)
  have hrLeDist : r ≤ ‖t - c‖ := hrDef ▸ (min_le_right _ _).trans (by linarith)
  have hrLt : r < delta := hrDef ▸ (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨D, hDDef⟩ : ∃ D, D = |B - logPotential S c t| + 1 := ⟨_, rfl⟩
  have hD : 0 < D := hDDef ▸ by positivity
  have hε : 0 < η / (2 * D) := by positivity
  obtain ⟨z, hz, hle⟩ := exists_circle_point_ge hAnalyticInput4 hloc hPoleGrowth hGrowthInf hc hr hε ht hrLeDist
  have hPsiLt : ψ z < ψ c + η / 2 := by
    have h := hball (x := z) (by rw [dist_eq_norm, hz]; exact hrLt)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hwz : η / (2 * D) * logPotential S c z ≤ η / (2 * D) * B :=
    mul_le_mul_of_nonneg_left (hB ▸ auxiliary_le_on_circle hz) hε.le
  have key : η / (2 * D) * (B - logPotential S c t) ≤ η / 2 := by
    calc η / (2 * D) * (B - logPotential S c t) ≤ η / (2 * D) * D := by
          gcongr
          linarith [le_abs_self (B - logPotential S c t)]
      _ = η / 2 := by field_simp
  nlinarith [hle, hwz, key, hPsiLt]

theorem constancy_of_slow_growth : ConstancyFromLaplacianFacts := by
  intro hAnalyticInput4 S ψ hloc hPoleGrowth hGrowthInf t ht t' ht'
  exact le_antisymm (le_value_at_center hAnalyticInput4 hloc hPoleGrowth hGrowthInf ht ht')
    (le_value_at_center hAnalyticInput4 hloc hPoleGrowth hGrowthInf ht' ht)

end Siegel2.AnalyticUniformization
