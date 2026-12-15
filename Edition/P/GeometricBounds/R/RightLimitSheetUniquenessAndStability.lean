/- Reading edition
Uses a locally unique continuous root and frame enumerations to establish existence,
uniqueness and stability of right limit sheets at regular curve points.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open RootMonodromy

variable {k d : ℕ}

private lemma exists_local_unique_continuous_root (hP : RootCoveringProps) (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (T y : ℂ)
    (hs : (u.F T).Separable) (hr : (u.F T).IsRoot y) :
    ∃ (σ : WeightedPlaneAndMonicCoefficients k d × ℂ → ℂ) (N : Set (WeightedPlaneAndMonicCoefficients k d × ℂ)) (ε : ℝ), 0 < ε ∧ IsOpen N ∧ (u, T) ∈ N ∧
      ContinuousOn σ N ∧ σ (u, T) = y ∧ ∀ p ∈ N, (p.1.F p.2).Separable ∧ (p.1.F p.2).IsRoot (σ p) ∧
        ‖σ p - y‖ < ε / 2 ∧ ∀ y', (p.1.F p.2).IsRoot y' → ‖y' - y‖ < ε → y' = σ p := by
  obtain ⟨hcov, hCoverAux4, -⟩ := hP k d hk
  let E := {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let e₀ : E := ⟨((u, T), y), hr⟩
  obtain ⟨e, he₀, hfe⟩ := hcov.isLocalHomeomorphOn e₀ hs
  obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 e.open_source
  have ht₀ : ((u, T), y) ∈ t := by
    have : e₀ ∈ Subtype.val ⁻¹' t := hte ▸ he₀
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht _ ht₀
  have hChartEqFst : ∀ q ∈ e.source, (e q) = q.1.1 := fun q _ => by rw [← hfe]
  have hsymm : ∀ p ∈ e.target, (e.symm p).1.1 = p := fun p hp => by
    rw [← hChartEqFst _ (e.map_target hp), e.right_inv hp]
  set σ : WeightedPlaneAndMonicCoefficients k d × ℂ → ℂ := fun p => (e.symm p).1.2 with hSigmaDef
  have hContOn5 : ContinuousOn σ e.target :=
    (by fun_prop : Continuous fun q : E => q.1.2).comp_continuousOn e.continuousOn_symm
  have hT : (u, T) ∈ e.target := by
    have := e.map_source he₀
    rwa [hChartEqFst _ he₀] at this
  have hSigmaEqY : σ (u, T) = y := by
    have : e.symm (e e₀) = e₀ := e.left_inv he₀
    rw [hChartEqFst _ he₀] at this
    show (e.symm (u, T)).1.2 = y
    rw [this]
  set N₀ := e.target ∩ ball (u, T) ε ∩ {w | (w.1.F w.2).Separable}
  have hN₀ : IsOpen N₀ := (e.open_target.inter isOpen_ball).inter hCoverAux4
  refine ⟨σ, N₀ ∩ σ ⁻¹' ball y (ε / 2), ε, hε, (hContOn5.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hN₀ isOpen_ball,
    ⟨⟨⟨hT, mem_ball_self hε⟩, hs⟩, by simp [hSigmaEqY, hε]⟩,
    hContOn5.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)), hSigmaEqY,
    fun p hp => ?_⟩
  obtain ⟨⟨⟨hParamMem, hpb⟩, hps⟩, hPointSpec⟩ := hp
  have hIsRoot2 : (p.1.F p.2).IsRoot (σ p) := by
    have := (e.symm p).2
    rwa [hsymm p hParamMem] at this
  refine ⟨?_, hIsRoot2, by simpa [dist_eq_norm] using hPointSpec, fun y' hy' hdy => ?_⟩
  · exact hps
  · let q : E := ⟨(p, y'), hy'⟩
    have hq : q ∈ e.source := by
      have : q.1 ∈ t := hball (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hpb, by simpa [dist_eq_norm] using hdy⟩)
      rw [← hte]; exact this
    have h1 : e.symm (e q) = q := e.left_inv hq
    rw [hChartEqFst _ hq] at h1
    change e.symm p = q at h1
    show y' = (e.symm p).1.2
    rw [h1]

private lemma eventually_regular_vertical_line (hP : RootCoveringProps) (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (x : ℝ) :
    ∀ᶠ b in 𝓝[≠] x, ∀ t, IsSeparableAt u b t := by
  have hfin : {T | ¬(u.F T).Separable}.Finite := ((hP k d hk).2.2 u).2.1
  have hB : (Complex.re '' {T | ¬(u.F T).Separable} \ {x})ᶜ ∈ 𝓝 x :=
    ((hfin.image _).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with b hb hbx t
  by_contra hBadCard
  exact hb ⟨⟨⟨b, t⟩, hBadCard, rfl⟩, hbx⟩

private lemma frame_value_isRoot (S : Frame k d) {u : WeightedPlaneAndMonicCoefficients k d} {a : ℝ} (h : ℝ) (ha : ∀ t, IsSeparableAt u a t) (j : Fin k) :
    (u.F ⟨a, h⟩).IsRoot (S.Y j (u, a, h)) := by
  have hm := (S.line u a h ha).1.mapsTo (mem_univ j)
  rw [mem_rootSet] at hm
  simpa [IsRoot, coe_aeval_eq_eval] using hm.2

private lemma exists_frame_value_eq_root (S : Frame k d) {u : WeightedPlaneAndMonicCoefficients k d} {a h : ℝ} {y : ℂ} (ha : ∀ t, IsSeparableAt u a t)
    (hy : (u.F ⟨a, h⟩).IsRoot y) : ∃ j, S.Y j (u, a, h) = y := by
  have hm : y ∈ (u.F ⟨a, h⟩).rootSet ℂ :=
    mem_rootSet.2 ⟨(ha h).ne_zero, by simpa [coe_aeval_eq_eval] using hy⟩
  obtain ⟨j, -, hj⟩ := (S.line u a h ha).1.surjOn hm
  exact ⟨j, hj⟩

private lemma continuous_complex_mk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := by
  have : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp
  rw [this]; fun_prop

theorem right_limit_sheet_stability : RightLimitSheetStabilityStep := by
  intro C k d S u hk z hz
  obtain ⟨-, hsep, hIsRoot2⟩ := hz
  obtain ⟨σ, N, ε, hε, hOpenN, hN, hContOn5, hSigmaRoot, hRootUnique⟩ := exists_local_unique_continuous_root C.hCellsAtInfinity hk u z.1 z.2 hsep hIsRoot2
  set x₀ := z.1.re with hx₀
  set h := z.1.im with hh
  set L : ℝ → WeightedPlaneAndMonicCoefficients k d × ℂ := fun x => (u, ⟨x, h⟩) with hLDef
  have hLc : Continuous L := continuous_const.prodMk (continuous_complex_mk.comp (continuous_id.prodMk continuous_const))
  have hLAtBase : L x₀ = (u, z.1) := by simp [hLDef, hx₀, hh]
  obtain ⟨ρ, hρ, hNearMemN⟩ := Metric.eventually_nhds_iff.1 (hLc.tendsto x₀ (hLAtBase ▸ hOpenN.mem_nhds hN))
  have hright : ∀ᶠ b in 𝓝[>] x₀, ∀ t, IsSeparableAt u b t :=
    (eventually_regular_vertical_line C.hCellsAtInfinity hk u x₀).filter_mono (nhdsWithin_mono _ fun b hb => ne_of_gt hb)
  obtain ⟨c, hc, hIooSubset⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hright
  set c' := min c (x₀ + ρ / 2) with hc'
  have hBaseLtEndpoint : x₀ < c' := lt_min hc (by linarith)
  have hI : ∀ b ∈ Ioo x₀ c', (∀ t, IsSeparableAt u b t) ∧ L b ∈ N := fun b hb =>
    ⟨hIooSubset ⟨hb.1, hb.2.trans_le (min_le_left _ _)⟩, hNearMemN (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2, min_le_right c (x₀ + ρ / 2)])⟩
  have hBranchExists : ∀ b ∈ Ioo x₀ c', ∃ j, S.Y j (u, b, h) = σ (L b) := fun b hb =>
    exists_frame_value_eq_root S (hI b hb).1 (hRootUnique _ (hI b hb).2).2.1
  classical
  let J : ℝ → Fin k := fun b => if hb : ∃ j, S.Y j (u, b, h) = σ (L b) then hb.choose else ⟨0, hk⟩
  have hYJEqSigma : ∀ b ∈ Ioo x₀ c', S.Y (J b) (u, b, h) = σ (L b) := fun b hb => by
    simp only [J, dite_eq_left (hBranchExists b hb)]; exact (hBranchExists b hb).choose_spec
  have hJLocallyConstant : ∀ b₀ ∈ Ioo x₀ c', ∀ᶠ b in 𝓝 b₀, J b = J b₀ := fun b₀ hb₀ => by
    have hY : ContinuousAt (fun b : ℝ => S.Y (J b₀) (u, b, h)) b₀ :=
      ((S.line u b₀ h (hI b₀ hb₀).1).2.1 (J b₀)).comp (f := fun b : ℝ => (u, b, h)) (by fun_prop)
    have hYJMemBall : S.Y (J b₀) (u, b₀, h) ∈ ball z.2 ε := by
      rw [mem_ball, dist_eq_norm, hYJEqSigma b₀ hb₀]; linarith [(hRootUnique _ (hI b₀ hb₀).2).2.2.1]
    filter_upwards [hY.eventually (isOpen_ball.mem_nhds hYJMemBall), isOpen_Ioo.mem_nhds hb₀] with b hb hbMem28
    have h1 : S.Y (J b₀) (u, b, h) = σ (L b) :=
      (hRootUnique _ (hI b hbMem28).2).2.2.2 _ (frame_value_isRoot S h (hI b hbMem28).1 _) (by simpa [dist_eq_norm] using hb)
    exact (S.line u b h (hI b hbMem28).1).1.injOn (mem_univ _) (mem_univ _) ((hYJEqSigma b hbMem28).trans h1.symm)
  have hJContinuousOn : ContinuousOn J (Ioo x₀ c') := fun b hb =>
    ContinuousAt.continuousWithinAt (tendsto_const_nhds.congr' ((hJLocallyConstant b hb).mono fun _ h => h.symm))
  set b₁ := (x₀ + c') / 2 with hbDef5
  have hb₁ : b₁ ∈ Ioo x₀ c' := ⟨by rw [hbDef5]; linarith, by rw [hbDef5]; linarith⟩
  set v := J b₁
  have hYVEqSigma : ∀ b ∈ Ioo x₀ c', S.Y v (u, b, h) = σ (L b) := fun b hb => by
    rw [show v = J b from isPreconnected_Ioo.constant hJContinuousOn hb₁ hb]; exact hYJEqSigma b hb
  have hBranchLimit : IsRightLimitSheet S u z v := by
    have hlim : Tendsto (σ ∘ L) (𝓝 x₀) (𝓝 z.2) := by
      have := (hContOn5.continuousAt (hOpenN.mem_nhds hN)).tendsto.comp (hLc.tendsto x₀)
      rwa [hSigmaRoot] at this
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hBaseLtEndpoint] with b hb
    exact (hYVEqSigma b hb).symm
  have huniq : ∀ v', IsRightLimitSheet S u z v' → v' = v := fun v' hv' => by
    obtain ⟨b, hb, hbMem28⟩ := ((hv'.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))).and
      (Ioo_mem_nhdsGT hBaseLtEndpoint)).exists
    have h1 : S.Y v' (u, b, h) = σ (L b) :=
      (hRootUnique _ (hI b hbMem28).2).2.2.2 _ (frame_value_isRoot S h (hI b hbMem28).1 _) (by simpa [dist_eq_norm] using hb)
    exact (S.line u b h (hI b hbMem28).1).1.injOn (mem_univ _) (mem_univ _) (h1.trans (hYVEqSigma b hbMem28).symm)
  refine ⟨⟨v, hBranchLimit, huniq⟩, fun v₀ hv₀ => ?_⟩
  obtain rfl := huniq v₀ hv₀

  filter_upwards [Ioo_mem_nhdsGT hBaseLtEndpoint] with b hb
  have hK : ∀ x ∈ Icc (x₀ - ρ / 2) b, L x ∈ N := fun x hx => hNearMemN (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hb.2, min_le_right c (x₀ + ρ / 2)])
  have hEventuallySegmentMemN : ∀ᶠ p in 𝓝 (u, h), ∀ x ∈ Icc (x₀ - ρ / 2) b, (p.1, (⟨x, p.2⟩ : ℂ)) ∈ N :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      (((continuous_fst.comp continuous_fst).prodMk (continuous_complex_mk.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).tendsto ((u, h), x)).eventually
        (hOpenN.mem_nhds (hK x hx))

  have hAllT : ∀ t, IsSeparableAt u b t := (hI b hb).1
  have hw₁ : ∀ᶠ w in 𝓝 (u, z), ∀ x ∈ Icc (x₀ - ρ / 2) b, (w.1, (⟨x, w.2.1.im⟩ : ℂ)) ∈ N :=
    (((continuous_fst.prodMk (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))).tendsto
      (u, z))).eventually hEventuallySegmentMemN
  have hw₂ : ∀ᶠ w in 𝓝 (u, z), ∀ t, IsSeparableAt w.1 b t :=
    ((continuous_fst.prodMk continuous_const).tendsto (u, z)).eventually (S.line u b h hAllT).2.2
  have hw₃ : ∀ᶠ w in 𝓝 (u, z), S.Y v (w.1, b, w.2.1.im) ∈ ball z.2 ε := by
    have hY : ContinuousAt (fun w : WeightedPlaneAndMonicCoefficients k d × ℂ × ℂ => S.Y v (w.1, b, w.2.1.im)) (u, z) :=
      ((S.line u b h hAllT).2.1 v).comp (f := fun w : WeightedPlaneAndMonicCoefficients k d × ℂ × ℂ => (w.1, b, w.2.1.im)) (by fun_prop)
    refine hY.eventually (isOpen_ball.mem_nhds ?_)
    rw [mem_ball, dist_eq_norm]
    change ‖S.Y v (u, b, h) - z.2‖ < ε
    rw [hYVEqSigma b hb]; linarith [(hRootUnique _ (hI b hb).2).2.2.1]
  have hw₄ : ∀ᶠ w in 𝓝 (u, z), w.2.2 ∈ ball z.2 ε ∧ w.2.1.re ∈ Ioo (x₀ - ρ / 2) b := by
    have hc₂ : Continuous fun w : WeightedPlaneAndMonicCoefficients k d × ℂ × ℂ => (w.2.2, w.2.1.re) := by fun_prop
    have := (hc₂.tendsto (u, z)).eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      (show (z.2, z.1.re) ∈ ball z.2 ε ×ˢ Ioo (x₀ - ρ / 2) b from ⟨mem_ball_self hε, by linarith, hb.1⟩))
    exact this
  filter_upwards [hw₁, hw₂, hw₃, hw₄] with w hwt hwr hwy ⟨hwBall, hwl, hwb⟩ _ v' hv'

  have hEventuallyMono := (eventually_regular_vertical_line C.hCellsAtInfinity hk w.1 w.2.1.re).filter_mono
    (nhdsWithin_mono _ fun b hb => ne_of_gt hb)
  filter_upwards [hEventuallyMono, Ioo_mem_nhdsGT hwb, hv'.eventually (isOpen_ball.mem_nhds hwBall)] with b' hLeftCond hCoeffEq10 hMulShift2
  have hSegmentMemN : ∀ x ∈ Icc b' b, (w.1, (⟨x, w.2.1.im⟩ : ℂ)) ∈ N := fun x hx =>
    hwt x ⟨by linarith [hx.1, hCoeffEq10.1, hwl], hx.2⟩
  have hadm : IsSeparableRectangle w.1 b' b w.2.1.im := ⟨hCoeffEq10.2.le, fun t => ⟨hLeftCond t, hwr t⟩, fun x hx => (hRootUnique _ (hSegmentMemN x hx)).1⟩
  refine ⟨hadm, ?_⟩
  obtain ⟨η, hChartAux, hScaleNorm, hEtaBound, hCoeffEq⟩ := S.cross w.1 b' b w.2.1.im v' hadm
  have key : ∀ x ∈ Icc b' b, ‖η x - z.2‖ < ε → η x = σ (w.1, ⟨x, w.2.1.im⟩) := fun x hx hd =>
    (hRootUnique _ (hSegmentMemN x hx)).2.2.2 _ (hScaleNorm x hx) hd
  have hLeftMemIcc : b' ∈ Icc b' b := ⟨le_rfl, hCoeffEq10.2.le⟩
  have hRightMemIcc : b ∈ Icc b' b := ⟨hCoeffEq10.2.le, le_rfl⟩
  have hstart : ‖η b' - z.2‖ < ε / 2 := by
    have hd : ‖η b' - z.2‖ < ε := by rw [hEtaBound]; simpa [dist_eq_norm] using hMulShift2
    rw [key b' hLeftMemIcc hd]; exact (hRootUnique _ (hSegmentMemN b' hLeftMemIcc)).2.2.1
  have hEndNormLt : ‖η b - z.2‖ < ε := by
    by_contra hNonzero
    push Not at hNonzero
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc hCoeffEq10.2.le ((hChartAux.sub continuousOn_const).norm)
      (show 3 * ε / 4 ∈ Icc ‖η b' - z.2‖ ‖η b - z.2‖ from ⟨by linarith, by linarith⟩)
    have hNormEqThreeQuarters : ‖η x - z.2‖ = 3 * ε / 4 := hxv
    have hxd : ‖η x - z.2‖ < ε := by linarith
    have h1 := (hRootUnique _ (hSegmentMemN x hx)).2.2.1
    rw [← key x hx hxd] at h1
    linarith
  have h1 : S.Y (S.M w.1 b' b w.2.1.im v') (w.1, b, w.2.1.im) = σ (w.1, ⟨b, w.2.1.im⟩) := by
    rw [← hCoeffEq]; exact key b hRightMemIcc hEndNormLt
  have h2 : S.Y v (w.1, b, w.2.1.im) = σ (w.1, ⟨b, w.2.1.im⟩) :=
    (hRootUnique _ (hSegmentMemN b hRightMemIcc)).2.2.2 _ (frame_value_isRoot S _ hwr _) (by simpa [dist_eq_norm] using hwy)
  exact (S.line w.1 b w.2.1.im hwr).1.injOn (mem_univ _) (mem_univ _) (h1.trans h2.symm)

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
