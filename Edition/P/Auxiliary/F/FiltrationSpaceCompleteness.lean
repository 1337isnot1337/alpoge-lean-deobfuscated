/- Reading edition
Combines Fatou-type bounds, almost-everywhere convergence along subsequences, and
second-moment tail estimates to show that Cauchy sequences of filtrations under the
filtration distance converge to a limiting filtration.
-/

module

public import P.Auxiliary.F.FiltrationDistanceMetricAxioms

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.FiltrationDistance
open ValuedLattice Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem lintegral_le_of_ae_tendsto {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (rowSchedule : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha =>
          ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop :=
        lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' rowSchedule.frequently

theorem lintegral_step_dist_le (x y : Filtration2 L) :
    ∫⁻ a, ENNReal.ofReal (dist2 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(mass2 L) * filtrationDist x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_step_dist x y)
    (ae_of_all _ fun _ => valDist_nonneg _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integrable_step_dist_and_bound x y))

theorem ae_summable_step_dist {x y : ℕ → Filtration2 L} (h : Summable fun n => filtrationDist (x n) (y n)) :
    ∀ᵐ a, Summable fun n => dist2 ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (dist2 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurable_step_dist _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => lintegral_step_dist_le _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (filtrationDist_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n =>
    (measurable_step_dist (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (valDist_nonneg _ _)] using ENNReal.summable_toReal ha.ne

theorem exists_subseq_step_dist_tendsto_zero {x : ℕ → Filtration2 L} {y : Filtration2 L}
    (h : Tendsto (fun n => filtrationDist (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n => dist2 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m => filtrationDist (x m) y < (1 / 2 : ℝ) ^ n) fun n =>
      h.eventually (gt_mem_nhds (pow_pos (by norm_num) n))
  exact ⟨k, hk, (ae_summable_step_dist (x := fun n => x (k n)) (y := fun _ => y)
    (.of_nonneg_of_le (fun n => filtrationDist_nonneg _ _) (fun n => (hlt n).le)
      summable_geometric_two)).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem exists_limit_of_summable_dist {s : ℕ → L} (h : Summable fun n => dist2 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => dist2 (s n) b) atTop (𝓝 0) := by
  let _ : MetricSpace L := ValuedLattice.metricSpace2
  have _ := ValuedLattice.importedComplete (L := L)
  have h' : Summable fun n => dist (s n) (s (n + 1)) := h
  exact ⟨_, tendsto_iff_dist_tendsto_zero.1
    (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h')).choose_spec⟩

theorem exists_antitone_left_limit_ae {u : ℕ → Filtration2 L}
    (h : ∀ᵐ a, ∃ s, Tendsto (fun n => dist2 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => dist2 ((u n).step a) (y a)) atTop (𝓝 0) := by
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n => dist2 ((u n).step a) s) atTop (𝓝 0)}
  let w : ℝ → L := fun a => if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n => dist2 ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha => by
    simpa [w, ha] using ha.choose_spec
  have hWAntitoneOn : ∀ a ∈ A, ∀ c ∈ A, c ≤ a → w a ≤ w c := fun a ha c hc hca =>
    le_of_tendsto_of_le (hw a ha) (hw c hc) (Eventually.of_forall fun n => (u n).anti hca)
  let y : ℝ → L := fun a => ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h => le_iInf₂ fun c hc => iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have hWLeYOn : ∀ a ∈ A, w a ≤ y a := fun a ha => le_iInf₂ fun c hc => hWAntitoneOn a ha c hc.1 hc.2.le
  have hYLeWOfLt : ∀ a ∈ A, ∀ a', a < a' → y a' ≤ w a := fun a ha a' h => iInf₂_le a ⟨ha, h⟩
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb))
    (le_iInf₂ fun c hc => ?_), ?_⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩)
  · have hψ : Antitone fun a => val (y a) := fun a a' h => ValuedLattice.val_mono (anti h)
    filter_upwards [h, hψ.countable_not_continuousAt.ae_notMem volume] with a ha hca
    have hc : ContinuousAt (fun a => val (y a)) a := not_not.1 hca
    have hle : val (y a) ≤ val (w a) :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' => ValuedLattice.val_mono (hYLeWOfLt a ha a' h'))
    rw [← ValuedLattice.eq_of_le_of_val_le (hWLeYOn a ha) hle]
    exact hw a ha

theorem weighted_abs_tail_le_secondMoment (x : Filtration2 L) : ∫⁻ t in Ioi (0:ℝ), x.extendedGroupLaw {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.extendedGroupLaw) := by
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := x.extendedGroupLaw) (f := fun s => |s|)
    (ae_of_all _ fun s => abs_nonneg s) (by fun_prop) two_pos
  norm_num [Real.rpow_two, sq_abs] at lc
  rw [ofReal_integral_eq_lintegral_ofReal (memLp_two_id2 x).integrable_sq
    (ae_of_all _ fun s => sq_nonneg s), lc]
  exact le_mul_of_one_le_left zero_le (by norm_num)

theorem upper_tail_le_normFromZero_sq (x : Filtration2 L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.extendedGroupLaw) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (weighted_abs_tail_le_secondMoment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← distribution_Ici, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s hs => le_trans hs (le_abs_self s)) le_rfl

theorem lower_tail_le_normFromZero_sq (x : Filtration2 L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (mass2 L - val (x.step (-t)))) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.extendedGroupLaw) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (weighted_abs_tail_le_secondMoment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← distribution_Iio, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s (hs : s < -t) =>
    show t ≤ |s| by linarith [neg_le_abs s]) le_rfl

theorem tendsto_val_of_dist_tendsto_zero {s : ℕ → L} {b : L} (h : Tendsto (fun n => dist2 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact abs_val_sub_le_valDist _ _) h

theorem eq_zero_of_weighted_integrable {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  by_contra hNonzero
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) => by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le)))
  exact hNonzero (by simpa using (integrableOn_const_iff (C := c)).1 hi)

private theorem integrableOn_of_bounded_lintegral_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hStepAux5 : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (rowSchedule : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (f n t) ≤ ENNReal.ofReal B) :
    IntegrableOn g (Ioi 0) :=
  ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ hStepAux5))).2 ((lintegral_le_of_ae_tendsto hf lim (.of_forall rowSchedule)).trans_lt
      ENNReal.ofReal_lt_top)⟩

theorem isFiltration_of_ae_limit_bounded {u : ℕ → Filtration2 L} {y : ℝ → L} {B : ℝ} (anti : Antitone y)
    (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => dist2 ((u n).step a) (y a)) atTop (𝓝 0))
    (rowSchedule : ∀ n, ∫ s, s ^ 2 ∂(u n).extendedGroupLaw ≤ B) :
    IsFiltration y := by
  have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a => val (z a) := fun z hz =>
    Antitone.measurable fun _ _ h => ValuedLattice.val_mono (hz h)
  have hPos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    integrableOn_of_bounded_lintegral_limit (f := fun n t => t * val ((u n).step t))
      (fun n => measurable_id.mul (mv _ (u n).anti)) (measurable_id.mul (mv y anti))
      (fun t ht => mul_nonneg (le_of_lt ht) (Filtration2.val_nonneg _))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_val_of_dist_tendsto_zero ht).const_mul t))
      fun n => (upper_tail_le_normFromZero_sq (u n)).trans (ENNReal.ofReal_le_ofReal (rowSchedule n))
  have hWeightedValMeasurable : ∀ z : ℝ → L, Antitone z → Measurable fun t : ℝ => t * (mass2 L - val (z (-t))) :=
    fun z hz => measurable_id.mul (measurable_const.sub ((mv z hz).comp measurable_neg))
  have hWeightedValIntegrableOn : IntegrableOn (fun t => t * (mass2 L - val (y (-t)))) (Ioi 0) :=
    integrableOn_of_bounded_lintegral_limit (f := fun n t => t * (mass2 L - val ((u n).step (-t))))
      (fun n => hWeightedValMeasurable _ (u n).anti) (hWeightedValMeasurable y anti)
      (fun t ht => mul_nonneg (le_of_lt ht) (sub_nonneg.2 (Filtration2.val_le_total _)))
      (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        lim).mono fun t ht => ((tendsto_val_of_dist_tendsto_zero ht).const_sub _).const_mul t))
      fun n => (lower_tail_le_normFromZero_sq (u n)).trans (ENNReal.ofReal_le_ofReal (rowSchedule n))
  have bot : ⨅ a, y a = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq
    (eq_zero_of_weighted_integrable (g := fun t => val (y t)) hPos (Filtration2.val_nonneg _)
      fun t => ValuedLattice.val_mono (iInf_le y t)))
  have top : ⨆ a, y a = ⊤ := CompleteValuedLattice.eq_top_of_total_le (by
    linarith [eq_zero_of_weighted_integrable (g := fun t => mass2 L - val (y (-t))) hWeightedValIntegrableOn
      (sub_nonneg.2 (Filtration2.val_le_total (⨆ a, y a)))
      fun t => sub_le_sub_left (ValuedLattice.val_mono (le_iSup y (-t))) _])
  refine ⟨anti, left, top, bot, hPos, ?_⟩
  rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio] using hWeightedValIntegrableOn.neg

theorem secondMoment_le_dist_sq_add (x y : Filtration2 L) :
    ∫ s, s ^ 2 ∂x.extendedGroupLaw ≤ 2 * filtrationDist x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.extendedGroupLaw := by
  have h1 := ((memLp_joint_sub x y).integrable_sq).const_mul 2
  have h2 := ((memLp_snd_jointMeasure x y).integrable_sq).const_mul 2
  rw [← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), filtrationDist_sq_eq_integral, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (memLp_fst_jointMeasure x y).integrable_sq (h1.add h2) fun p => by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem symm_shiftOverlap_le_add_step_dist (x y v : Filtration2 L) (r : ℝ) :
    shiftOverlap x y r + shiftOverlap y x r ≤ shiftOverlap x v r + shiftOverlap v x r + ∫ a, dist2 (v.step a) (y.step a) := by
  have h1 := shiftOverlap_add_le2 x v y r 0
  have h2 := shiftOverlap_add_le2 y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : shiftOverlap v y 0 + shiftOverlap y v 0 = ∫ a, dist2 (v.step a) (y.step a) := by
    simpa [Filtration2.shiftOverlap, valDist_eq_rel_add_rel] using (integral_add (integrable_rel v y 0) (integrable_rel y v 0)).symm
  linarith

theorem lintegral_symm_shiftOverlap (x y : Filtration2 L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (shiftOverlap x y r + shiftOverlap y x r) =
      ENNReal.ofReal (filtrationDist x y ^ 2 / 2) := by
  rw [filtrationDist_sq_eq_sum_integrals, ← integral_add (integrableOn_pair x y) (integrableOn_pair y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r => shiftOverlap x y r + shiftOverlap y x r)
      ((integrableOn_pair x y).add (integrableOn_pair y x))
      (ae_of_all _ fun r => add_nonneg (shiftOverlap_nonneg _ _ _) (shiftOverlap_nonneg _ _ _))]

theorem dist_le_of_integral_step_dist_limit {x y : Filtration2 L} {v : ℕ → Filtration2 L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, dist2 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (rowSchedule : ∀ᶠ n in atTop, filtrationDist x (v n) ≤ C) : filtrationDist x y ≤ C := by
  have hε : ∀ n, 0 ≤ ∫ a, dist2 ((v n).step a) (y.step a) := fun n =>
    integral_nonneg fun a => valDist_nonneg _ _
  have hm : ∀ a b : Filtration2 L, Measurable (shiftOverlap a b) := fun a b => (shiftOverlap_antitone a b).measurable
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (shiftOverlap x y r + shiftOverlap y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine lintegral_le_of_ae_tendsto
      (f := fun n r => min (shiftOverlap x y r + shiftOverlap y x r) (shiftOverlap x (v n) r + shiftOverlap (v n) x r))
      (fun n => ((hm x y).add (hm y x)).min ((hm _ _).add (hm _ _)))
      (ae_of_all _ fun r => ?_) (rowSchedule.mono fun n hn => ?_)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using lim.const_sub (shiftOverlap x y r + shiftOverlap y x r)) tendsto_const_nhds
        (fun n => le_min (by linarith [hε n]) (by linarith [symm_shiftOverlap_le_add_step_dist x y (v n) r]))
        fun n => min_le_left _ _
    · refine (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [lintegral_symm_shiftOverlap]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [filtrationDist_nonneg x (v n)])
  rw [lintegral_symm_shiftOverlap, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [filtrationDist_nonneg x y]

theorem tendsto_dist (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => dist2 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => dist2 p (s n)) atTop (𝓝 (dist2 p b)) := by
  let _ : MetricSpace L := ValuedLattice.metricSpace2
  have h' : Tendsto (fun n => dist (s n) b) atTop (𝓝 0) := h
  exact tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 h')

theorem exists_limit_of_geometric_tail_bound (u : ℕ → Filtration2 L)
    (h : ∀ N n m, N ≤ n → N ≤ m → filtrationDist (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => filtrationDist (u n) y) atTop (𝓝 0) := by
  obtain ⟨y, anti, left, lim⟩ := exists_antitone_left_limit_ae (u := u)
    ((ae_summable_step_dist (x := u) (y := fun n => u (n + 1)) (.of_nonneg_of_le
      (fun n => filtrationDist_nonneg _ _) (fun n => (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha =>
      exists_limit_of_summable_dist (s := fun n => (u n).step a) ha)
  have hy : IsFiltration y := isFiltration_of_ae_limit_bounded (B := 2 + 2 * ∫ s, s ^ 2 ∂(u 0).extendedGroupLaw) anti left lim
    fun n => by
      nlinarith [secondMoment_le_dist_sq_add (u n) (u 0), h 0 n 0 (Nat.zero_le n) le_rfl, filtrationDist_nonneg (u n) (u 0)]
  have hHalfPowTendstoZero := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, dist2 ((u m).step a) ((Filtration2.of_dist_le2 y hy).step a) ≤ √(mass2 L) * (1 / 2) ^ m :=
    fun m => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_step_dist (u m) (Filtration2.of_dist_le2 y hy)) (ae_of_all _ fun a => valDist_nonneg _ _)]
    exact lintegral_le_of_ae_tendsto (fun j => measurable_step_dist (u m) (u j))
      (lim.mono fun a ha => tendsto_dist _ ha)
      ((eventually_ge_atTop m).mono fun j hj => (lintegral_step_dist_le _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  have hStepIntegralTendstoZero : Tendsto (fun m => ∫ a, dist2 ((u m).step a) ((Filtration2.of_dist_le2 y hy).step a)) atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun a => valDist_nonneg _ _) hl
      (by simpa using hHalfPowTendstoZero.const_mul (√(mass2 L)))
  exact ⟨Filtration2.of_dist_le2 y hy, squeeze_zero (fun n => filtrationDist_nonneg _ _) (fun n => dist_le_of_integral_step_dist_limit
    (v := u) (by positivity) hStepIntegralTendstoZero ((eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le))
    hHalfPowTendstoZero⟩

end AuxiliaryTheory.FiltrationDistance
