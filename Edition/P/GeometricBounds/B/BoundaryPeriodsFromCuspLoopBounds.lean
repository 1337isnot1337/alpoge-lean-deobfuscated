/- Reading edition
Combines trace estimates, loop bounds and boundary integral decomposition using smooth
cusp circles that avoid the branch points.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

private lemma isClosed_discriminantLocus {X : Type} (C : BranchedDomain X 1) : IsClosed (discriminantZeros C) := by
  have h : Continuous fun t : ℂ => MvPolynomial.eval (point2 t) C.Δ :=
    (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
  exact isClosed_eq h continuous_const

private lemma continuousOn_laplacian_of_contDiffOn {w : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hw : ContDiffOn ℝ 2 w s) :
    ContinuousOn (laplacian w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  unfold laplacian
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma loopAround_not_mem_discriminantLocus {X ι : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {β : ι → Option ℂ}
    {e : ι → ℕ} {σ : ι → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hC : C.HasCuspCharts β e σ r₀)
    (hb : ∀ c, b = some c → c ∈ discriminantZeros C) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) : punctureCircle b r θ ∉ discriminantZeros C := by
  intro h
  obtain ⟨hr₀, hsep, -, -⟩ := hC
  obtain ⟨h1, h2⟩ := hsep (punctureCircle b r θ) h
  cases b with
  | none =>
    have hn : ‖punctureCircle none r θ‖ = r⁻¹ := by
      simp [punctureCircle, norm_circleMap_zero, abs_of_pos hr]
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr'
    rw [hn] at h1
    linarith
  | some c =>
    have hc : MvPolynomial.eval (fun _ => c) C.Δ = 0 := hb c rfl
    have hn : ‖c - punctureCircle (some c) r θ‖ = r := by
      show ‖c - circleMap c r θ‖ = r
      rw [norm_sub_rev, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    have hcNe : c ≠ punctureCircle (some c) r θ := by
      intro hcEq
      have h0 : ‖c - punctureCircle (some c) r θ‖ = 0 := by rw [sub_eq_zero.2 hcEq, norm_zero]
      linarith
    have := h2 c hc hcNe
    rw [hn] at this
    linarith

private lemma circleMap_root_radius_mem_rootDisk {e : ℕ} {r r₀ : ℝ} (he : 0 < e) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) :
    circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ ∈ puncturedRootDisc e r₀ := by
  have hρ : 0 < r ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hr _
  have hn : ‖circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ‖ = r ^ ((e : ℝ)⁻¹) := by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hn
    exact hρ.ne' hn.symm
  · rw [hn, Real.rpow_inv_natCast_pow hr.le he.ne']
    exact hr'

private lemma cont_diff_puncture_map_circle (β : Option ℂ) (e : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ContDiff ℝ 1 fun θ => puiseuxCoord β e (circleMap 0 ρ θ) := by
  cases β with
  | none =>
    simp only [puiseuxCoord, Option.elim]
    refine ((contDiff_circleMap 0 ρ).pow e).inv fun θ => pow_ne_zero _ ?_
    intro h0
    have hn := norm_circleMap_zero ρ θ
    rw [h0, norm_zero] at hn
    exact hρ (abs_eq_zero.1 hn.symm)
  | some c =>
    simp only [puiseuxCoord, Option.elim]
    exact contDiff_const.add ((contDiff_circleMap 0 ρ).pow e)

private lemma contDiff_loopAround (b : Option ℂ) {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ 1 (punctureCircle b r) := by
  cases b with
  | none =>
    have : punctureCircle none r = fun θ => (circleMap 0 r θ)⁻¹ := rfl
    rw [this]
    refine (contDiff_circleMap 0 r).inv fun θ h0 => ?_
    have hn := norm_circleMap_zero r θ
    rw [h0, norm_zero] at hn
    exact hr (abs_eq_zero.1 hn.symm)
  | some c => exact contDiff_circleMap c r

private lemma tendsto_rpow_inv_nhds_gt_zero {e : ℕ} (he : 0 < e) :
    Tendsto (fun r : ℝ => r ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hInvPos : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 (e : ℝ)⁻¹ (Or.inr hInvPos.le)).tendsto
    rw [Real.zero_rpow hInvPos.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma finsum_sqrt_mul_le_ncard_mul_sqrt_sum {X : Type} {F : Set X} (hF : F.Finite) {μ : X → ℝ}
    (hμ : ∀ x ∈ F, 0 ≤ μ x) {c : ℝ} (hc : 0 ≤ c) :
    ∑ᶠ x ∈ F, √(μ x) * c ≤ F.ncard * (√(∑ᶠ x ∈ F, μ x) * c) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    Set.ncard_eq_toFinset_card F hF]
  have key : ∀ x ∈ hF.toFinset, √(μ x) * c ≤ √(∑ y ∈ hF.toFinset, μ y) * c := by
    intro x hx
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hc
    exact Finset.single_le_sum (fun y hy => hμ y ((Set.Finite.mem_toFinset hF).1 hy)) hx
  calc ∑ x ∈ hF.toFinset, √(μ x) * c ≤ ∑ _x ∈ hF.toFinset, √(∑ y ∈ hF.toFinset, μ y) * c :=
        Finset.sum_le_sum key
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma finsum_apply {X : Type} {F : Set X} (hF : F.Finite) (a : X → ℂ →L[ℝ] ℝ) (v : ℂ) :
    (∑ᶠ x ∈ F, a x) v = ∑ᶠ x ∈ F, a x v := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    FunLike.coe_sum, Finset.sum_apply]

private lemma intervalIntegral_le_of_le_of_nonneg {f g : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hg : IntervalIntegrable g volume 0 l)
    (hle : ∀ θ ∈ Icc 0 l, f θ ≤ g θ) (hg0 : ∀ θ ∈ Icc 0 l, 0 ≤ g θ) :
    ∫ θ in (0 : ℝ)..l, f θ ≤ ∫ θ in (0 : ℝ)..l, g θ := by
  by_cases hf : IntervalIntegrable f volume 0 l
  · exact intervalIntegral.integral_mono_on hl hf hg hle
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hl hg0

theorem boundary_periods_from_loop_bounds : BoundaryPeriodsFromLoopBounds := by
  intro hAddLaws hGauge transitionProductEntryBound hTail X Z G T _ _ _ _ _ C π c w μ a u k β e σ r₀ m b hC hπ hconn
    hData33 hMeasure hb
  obtain ⟨ha, hμ, hμ0, hW, -, hWSpec⟩ := hGauge X Z G T C π c w μ a u hC hπ hconn
  have hLawProp := (hAddLaws.hAddition3 1 X C hC).2.1
  have hEventually := Filter.eventually_all.2 fun i =>
    (tendsto_rpow_inv_nhds_gt_zero (hData33.2.2.1 i).1).eventually (hMeasure i)
  filter_upwards [hEventually, Ioo_mem_nhdsGT hData33.1] with r hrMem6 hr
  have hI : ∀ i ∈ Finset.univ.filter (fun i => β i = b),
      |(∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
          (deriv (fun θ => puiseuxCoord b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ)) - m i| ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
          ‖deriv (fun θ => puiseuxCoord b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    intro i hi
    have hβ : β i = b := (Finset.mem_filter.1 hi).2
    obtain ⟨he, -, hcont, hσ⟩ := hData33.2.2.1 i
    have hρ : 0 < r ^ ((e i : ℝ)⁻¹) := Real.rpow_pos_of_pos hr.1 _
    have hmem := circleMap_root_radius_mem_rootDisk he hr.1 hr.2
    refine transitionProductEntryBound X Z G T C π c w μ a u (fun θ => σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
      (fun θ => puiseuxCoord b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) (2 * Real.pi) (m i) hC hπ hconn
      Real.two_pi_pos ?_ (cont_diff_puncture_map_circle b (e i) hρ.ne') ?_ ?_ (hrMem6 i)
    · exact (hcont.comp_continuous (continuous_circleMap 0 _) hmem).continuousOn
    · intro θ _
      obtain ⟨h1, h2⟩ := hσ _ (hmem θ)
      exact ⟨h1, hβ ▸ h2⟩
    · have h := periodic_circleMap 0 (r ^ ((e i : ℝ)⁻¹)) 0
      rw [zero_add] at h
      simp only [h]
  have hSumA : punctureCircleIntegral (fun t v => ∑ᶠ x ∈ C.stableLead (point2 t), a x v) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
        (deriv (fun θ => puiseuxCoord b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ) := by
    refine hTail X C k β e σ r₀ r (fun x => ⇑(a x)) b hData33 hr.1 hr.2 hb ?_ ?_
    · exact (ha.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
    · intro x v l _
      exact (a x).map_smul l v
  have hSumNorm : punctureCircleIntegral (fun t v => ∑ᶠ x ∈ C.stableLead (point2 t), √(μ x) * ‖v‖) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
        ‖deriv (fun θ => puiseuxCoord b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    refine hTail X C k β e σ r₀ r (fun x v => √(μ x) * ‖v‖) b hData33 hr.1 hr.2 hb ?_ ?_
    · exact (Real.continuous_sqrt.comp_continuousOn (hμ.comp continuousOn_fst fun p hp => hp.1)).mul
        (continuous_norm.comp continuous_snd).continuousOn
    · intro x v l hl
      simp only [norm_smul, Real.norm_of_nonneg hl]
      ring
  have hA : punctureCircleIntegral (fun t => ⇑(∑ᶠ x ∈ C.stableLead (point2 t), a x)) b r =
      punctureCircleIntegral (fun t v => ∑ᶠ x ∈ C.stableLead (point2 t), a x v) b r := by
    unfold punctureCircleIntegral
    congr 1
    funext θ
    exact finsum_apply (hC.2.2.2 _) a _
  have hB : punctureCircleIntegral (fun t v => ∑ᶠ x ∈ C.stableLead (point2 t), √(μ x) * ‖v‖) b r ≤
      C.indexWeight * punctureCircleIntegral (fun t v => √(laplacian (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), w x) t) * ‖v‖) b r := by
    have hOpen := continuousOn_laplacian_of_contDiffOn (isClosed_discriminantLocus C).isOpen_compl hW
    have hNonzero2 := contDiff_loopAround b hr.1.ne'
    have hnot := loopAround_not_mem_discriminantLocus hData33 hb hr.1 hr.2
    unfold punctureCircleIntegral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_le_of_le_of_nonneg Real.two_pi_pos.le ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((Real.continuous_sqrt.comp (hOpen.comp_continuous hNonzero2.continuous hnot)).mul
        (hNonzero2.continuous_deriv le_rfl).norm)
    · intro θ _
      have ht := hnot θ
      dsimp only
      rw [(hWSpec _ ht).1, ← hLawProp (point2 (punctureCircle b r θ)) ht]
      exact finsum_sqrt_mul_le_ncard_mul_sqrt_sum (hC.2.2.2 _) (fun x hx => hμ0 x hx.1) (norm_nonneg _)
    · intro θ _
      positivity
  rw [hA, hSumA, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hI).trans ?_)
  rw [← hSumNorm]
  exact hB

end ArithmeticCore.MilnorWood2.Order
