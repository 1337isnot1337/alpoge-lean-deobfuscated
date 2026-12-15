/- Reading edition
Combines almost-everywhere convergence of filtration steps, uniform second-moment bounds,
and distance estimates to construct limits for sequences with geometrically decreasing
tail diameters.
-/

module

public import P.Auxiliary.F.FiltrationDistanceTriangleAndSeparation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.Filtration5
open ValuedLattice Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem lintegral_le_of_ae_tendsto {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (rowSchedule : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' rowSchedule.frequently

theorem lintegral_step_dist_le (x y : Filtration2 L) :
    ∫⁻ a, ENNReal.ofReal (dist2 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(mass2 L) * filtrationDist x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_step_dist x y) (.of_forall fun a => valDist_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (integrable_step_dist_and_bound x y)

theorem ae_summable_step_dist {x y : ℕ → Filtration2 L} (h : Summable fun n => filtrationDist (x n) (y n)) :
    ∀ᵐ a, Summable fun n => dist2 ((x n).step a) ((y n).step a) := by
  have measurable_coe_real : ∀ n, Measurable fun a => ENNReal.ofReal (dist2 ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_step_dist _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (dist2 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurable_coe_real n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => lintegral_step_dist_le (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (filtrationDist_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum measurable_coe_real) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (valDist_nonneg _ _)] using ENNReal.summable_toReal ha.ne

theorem exists_subseq_step_dist_tendsto_zero {x : ℕ → Filtration2 L} {y : Filtration2 L} (h : Tendsto (fun n => filtrationDist (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => dist2 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => filtrationDist (x (k n)) y :=
    .of_nonneg_of_le (fun n => filtrationDist_nonneg _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (ae_summable_step_dist (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem exists_limit_of_summable_dist {s : ℕ → L} (h : Summable fun n => dist2 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => dist2 (s n) b) atTop (𝓝 0) := by
  let := ValuedLattice.toMetricSpace2 (L := L)
  have hCauchy : CauchySeq s := cauchySeq_of_summable_dist h
  exact exists_limit_of_cauchy s (Metric.cauchySeq_iff.1 hCauchy)

theorem exists_antitone_left_limit_ae {u : ℕ → Filtration2 L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => dist2 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => dist2 ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => dist2 ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    le_of_tendsto_of_le (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have hValAnti : Antitone fun a => val (y a) := fun a b h => ValuedLattice.val_mono (anti h)
    filter_upwards [h, hValAnti.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using ValuedLattice.val_mono (below a ha b hb)
    exact eq_of_le_of_val_le (above a ha) le ▸ hs a ha

theorem weighted_abs_tail_le_secondMoment (x : Filtration2 L) : ∫⁻ t in Ioi (0:ℝ), x.extendedGroupLaw {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.extendedGroupLaw) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.extendedGroupLaw (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (memLp_two_weighted_sum x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem upper_tail_le_normFromZero_sq (x : Filtration2 L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.extendedGroupLaw) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (weighted_abs_tail_le_secondMoment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← distribution_Ici, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem lower_tail_le_normFromZero_sq (x : Filtration2 L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (mass2 L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.extendedGroupLaw) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (weighted_abs_tail_le_secondMoment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← distribution_Iio, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_val_of_dist_tendsto_zero {s : ℕ → L} {b : L} (h : Tendsto (fun n => dist2 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_le_valDist _ _) h)

theorem eq_zero_of_weighted_integrable {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem isFiltration_of_ae_limit_bounded {u : ℕ → Filtration2 L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => dist2 ((u n).step a) (y a)) atTop (𝓝 0)) (rowSchedule : ∀ n, ∫ s, s ^ 2 ∂(u n).extendedGroupLaw ≤ B) :
    IsFiltration y := by
  have measurable_coe_real : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => ValuedLattice.val_mono (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun hMeas g₀ le => ⟨(measurable_id'.mul hMeas).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (measurable_coe_real anti) (fun _ => CompleteValuedLattice.val_nonneg _) <| lintegral_le_of_ae_tendsto
      (fun n => measurable_id'.mul (measurable_coe_real (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_val_of_dist_tendsto_zero ht).const_mul t))
      (.of_forall fun n => (upper_tail_le_normFromZero_sq (u n)).trans (ENNReal.ofReal_le_ofReal (rowSchedule n)))
  have neg : IntegrableOn (fun t => t * (mass2 L - val (y (-t)))) (Ioi 0) :=
    finite (((measurable_coe_real anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (CompleteValuedLattice.val_le_total _)) <|
      lintegral_le_of_ae_tendsto (fun n => measurable_id'.mul (((measurable_coe_real (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_val_of_dist_tendsto_zero ht).const_sub _).const_mul t))
        (.of_forall fun n => (lower_tail_le_normFromZero_sq (u n)).trans (ENNReal.ofReal_le_ofReal (rowSchedule n)))
  refine ⟨anti, left, CompleteValuedLattice.eq_top_of_total_le (sub_nonpos.1 (le_of_eq ?_)), CompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq ?_), pos, ?_⟩
  · exact eq_zero_of_weighted_integrable neg (sub_nonneg.2 (CompleteValuedLattice.val_le_total _))
      fun t => sub_le_sub_left (ValuedLattice.val_mono (le_iSup y _)) _
  · exact eq_zero_of_weighted_integrable pos (CompleteValuedLattice.val_nonneg _) fun t => ValuedLattice.val_mono (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem secondMoment_le_dist_sq_add (x y : Filtration2 L) : ∫ s, s ^ 2 ∂x.extendedGroupLaw ≤ 2 * filtrationDist x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.extendedGroupLaw := by
  have i₁ := (memLp_joint_sub x y).integrable_sq.const_mul 2
  have i₂ := (memLp_snd_jointMeasure x y).integrable_sq.const_mul 2
  rw [← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), filtrationDist_sq_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (memLp_fst_jointMeasure x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem symm_shiftOverlap_le_add_step_dist (x y v : Filtration2 L) (r : ℝ) :
    shiftOverlap x y r + shiftOverlap y x r ≤ shiftOverlap x v r + shiftOverlap v x r + ∫ a, dist2 (v.step a) (y.step a) := by
  have h₁ := shiftOverlap_add_le2 x v y r 0
  have h₂ := shiftOverlap_add_le2 y v x 0 r
  have h₃ := integral_add (integrable_rel v y 0) (integrable_rel y v 0)
  simp only [add_zero, zero_add, sub_zero, ← valDist_eq_rel_add_rel, shiftOverlap] at *
  linarith

theorem lintegral_symm_shiftOverlap (x y : Filtration2 L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (shiftOverlap x y r + shiftOverlap y x r) = ENNReal.ofReal (filtrationDist x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => shiftOverlap x y r + shiftOverlap y x r) (Ioi 0) := (integrableOn_pair x y).add (integrableOn_pair y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (shiftOverlap_nonneg _ _ _) (shiftOverlap_nonneg _ _ _)),
    filtrationDist_sq_eq_sum_integrals, integral_add (integrableOn_pair x y) (integrableOn_pair y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem dist_le_of_integral_step_dist_limit {x y : Filtration2 L} {v : ℕ → Filtration2 L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, dist2 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (rowSchedule : ∀ᶠ n in atTop, filtrationDist x (v n) ≤ C) : filtrationDist x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => shiftOverlap x (v n) r + shiftOverlap (v n) x r) atTop (𝓝 (shiftOverlap x y r + shiftOverlap y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := symm_shiftOverlap_le_add_step_dist x y (v n) r
    have h₂ := symm_shiftOverlap_le_add_step_dist x (v n) y r
    simp only [valDist_comm (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hBound := lintegral_le_of_ae_tendsto (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (shiftOverlap_antitone x (v n)).measurable.fun_add (shiftOverlap_antitone (v n) x).measurable) (.of_forall conv)
    (rowSchedule.mono fun n hn => by
      rw [lintegral_symm_shiftOverlap]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact filtrationDist_nonneg _ _))
  rw [lintegral_symm_shiftOverlap, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hBound
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_dist (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => dist2 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => dist2 p (s n)) atTop (𝓝 (dist2 p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := valDist_triangle p (s n) b
  have h₂ := valDist_triangle p b (s n)
  rw [valDist_comm b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem exists_limit_of_geometric_tail_bound (u : ℕ → Filtration2 L) (h : ∀ N n m, N ≤ n → N ≤ m → filtrationDist (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => filtrationDist (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => filtrationDist (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => filtrationDist_nonneg _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := exists_antitone_left_limit_ae ((ae_summable_step_dist sum).mono fun a => exists_limit_of_summable_dist)
  have rowSchedule : ∀ n, ∫ s, s ^ 2 ∂(u n).extendedGroupLaw ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).extendedGroupLaw := fun n => by
    refine (secondMoment_le_dist_sq_add (u n) (u 0)).trans ?_
    gcongr
    exacts [filtrationDist_nonneg _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : Filtration2 L := .of_dist_le2 s (isFiltration_of_ae_limit_bounded anti left lim rowSchedule)
  have hDistEventually : ∀ n, ∀ᶠ m in atTop, filtrationDist (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have hGeomTends : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, dist2 ((u n).step a) (y.step a) ≤ √(mass2 L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_step_dist _ y) (.of_forall fun a => valDist_nonneg _ _)]
    refine lintegral_le_of_ae_tendsto (fun m => measurable_step_dist (u n) (u m)) (lim.mono fun a => tendsto_dist _)
      ((hDistEventually n).mono fun m hm => (lintegral_step_dist_le _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, dist2 ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => valDist_nonneg _ _) one (by simpa using hGeomTends.const_mul √(mass2 L))
  exact ⟨y, squeeze_zero (fun n => filtrationDist_nonneg _ _) (fun n => dist_le_of_integral_step_dist_limit (by positivity) l1 (hDistEventually n)) hGeomTends⟩

end AuxiliaryTheory.Filtration5
