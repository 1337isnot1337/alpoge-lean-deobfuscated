/- Reading edition
Bounds a squared tile gap energy integral against dμ/μ by splitting it into level
indicator differences and exponential shell sums. Telescoping and counting estimates then
give an m log bound plus a shell correction.
-/

module
public import P.AuxiliaryBounds.C.CappedTowerProfileErrors

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates

open ZeroEstimates.RectangleRepresentation MeasureTheory

private def levelIndicator (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < aboveThresholdCount B c y then 1 else 0

private def intervalDifferenceKernel (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (levelIndicator B (heightGridLevel B A a) d (μ / w) - levelIndicator B (heightGridLevel B A (a + 1)) d (μ / w)) / μ

private def shellIncrement (g : ExtendedGridPoint) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  levelIndicator B (heightGridLevel B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    levelIndicator B (heightGridLevel B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

private def shellSumKernel (g : ExtendedGridPoint) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.windowBand i).indicator (fun x => shellIncrement g B A w a d i / x) μ

private theorem levelCount_antitone (B : ℕ) (c : ℝ) : Antitone fun μ : ℝ => aboveThresholdCount B c μ := by
  intro μ μ' h
  unfold aboveThresholdCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (weightedIterateProfile_antitone_mu B i h)⟩

private theorem measurable_levelIndicator_div (B : ℕ) (c : ℝ) (d : ℕ) {w : ℝ} (hw : 0 < w) :
    Measurable fun μ : ℝ => levelIndicator B c d (μ / w) := by
  have hmono : Antitone fun μ : ℝ => aboveThresholdCount B c (μ / w) :=
    fun x y hxy => levelCount_antitone B c (div_le_div_of_nonneg_right hxy hw.le)
  have hm := hmono.measurable
  unfold levelIndicator
  exact Measurable.ite (hm (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const
    measurable_const

private theorem levelIndicator_mem_unit (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : 0 ≤ levelIndicator B c d y ∧ levelIndicator B c d y ≤ 1 := by
  unfold levelIndicator
  split_ifs <;> norm_num

private theorem sum_levelIndicator_le_count (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, levelIndicator B c d y ≤ aboveThresholdCount B c y := by
  unfold levelIndicator
  rw [Finset.sum_boole]
  have hsub : (Finset.Ico 1 n).filter (fun d => d < aboveThresholdCount B c y) ⊆ Finset.range (aboveThresholdCount B c y) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact hd.2
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem integrable_intervalKernel {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (intervalDifferenceKernel B A j u w a d) := by
  unfold intervalDifferenceKernel
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hmeas : Measurable fun μ : ℝ =>
      (levelIndicator B (heightGridLevel B A a) d (μ / w) - levelIndicator B (heightGridLevel B A (a + 1)) d (μ / w)) / μ :=
    ((measurable_levelIndicator_div B _ d hw).sub (measurable_levelIndicator_div B _ d hw)).div measurable_id
  refine Measure.integrableOn_of_bounded (M := j⁻¹) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ.1
    have h1 := levelIndicator_mem_unit B (heightGridLevel B A a) d (μ / w)
    have h2 := levelIndicator_mem_unit B (heightGridLevel B A (a + 1)) d (μ / w)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ0]
    have habs : |levelIndicator B (heightGridLevel B A a) d (μ / w) - levelIndicator B (heightGridLevel B A (a + 1)) d (μ / w)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 1 / μ := div_le_div_of_nonneg_right habs hμ0.le
      _ ≤ j⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hj hμ.1.le

private theorem shell_left_pos (g : ExtendedGridPoint) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.beta_pos (Real.exp_pos _)

private theorem integrableOn_const_div_shell (g : ExtendedGridPoint) (i : ℕ) (c : ℝ) :
    IntegrableOn (fun x : ℝ => c / x) (g.windowBand i) := by
  have hp := shell_left_pos g i
  have hc : ContinuousOn (fun x : ℝ => c / x)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) :=
    continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hp hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem measurableSet_shell (g : ExtendedGridPoint) (i : ℕ) : MeasurableSet (g.windowBand i) := measurableSet_Ioc

private theorem integrable_shell_indicator (g : ExtendedGridPoint) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.windowBand i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff (measurableSet_shell g i)).2 (integrableOn_const_div_shell g i c)

private theorem integrable_shellSumKernel (g : ExtendedGridPoint) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    Integrable (shellSumKernel g B A w L I a d) := by
  unfold shellSumKernel
  exact integrable_finsetSum _ fun i _ => integrable_shell_indicator g i _

private theorem integral_const_div_on_cell (g : ExtendedGridPoint) (i : ℕ) (c : ℝ) :
    ∫ x in g.windowBand i, c / x = c * g.η := by
  have hp := shell_left_pos g i
  have hq : 0 < g.β * Real.exp ((i + 1) * g.η) := mul_pos g.beta_pos (Real.exp_pos _)
  have hpq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.eta_pos])) g.beta_pos.le
  unfold ExtendedGridPoint.windowBand
  rw [← intervalIntegral.integral_of_le hpq]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, mul_div_mul_left _ _ g.beta_pos.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem integral_shellSumKernel (g : ExtendedGridPoint) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), shellSumKernel g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, shellIncrement g B A w a d i * g.η := by
  unfold shellSumKernel
  rw [integral_finsetSum _ fun i _ => (integrable_shell_indicator g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : g.windowBand i ⊆ Set.Ioi 0 := fun x hx => lt_trans (shell_left_pos g i) hx.1
  rw [setIntegral_indicator (measurableSet_shell g i), Set.inter_eq_right.2 hsub, integral_const_div_on_cell]

private theorem sum_shellIncrement_telescope (g : ExtendedGridPoint) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (hLLeI : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, shellIncrement g B A w a d i =
      levelIndicator B (heightGridLevel B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        levelIndicator B (heightGridLevel B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, hLLeI using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold shellIncrement
    push_cast
    ring

private theorem sum_shellIncrement_le (g : ExtendedGridPoint) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (hLLeI : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, shellIncrement g B A w a d i ≤ (rectangleScale B : ℝ) / 8 + 3 := by
  simp_rw [sum_shellIncrement_telescope g B A w a _ hLLeI]
  set y := g.β * Real.exp (L * g.η) / w
  have hy : 0 < y := div_pos (shell_left_pos g L) hw
  have hc : 0 ≤ heightGridLevel B A (a + 1) := by
    unfold heightGridLevel profileHeightBound
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by unfold rectangleScale; norm_cast; omega)))) (Nat.cast_nonneg _)
  calc _ ≤ ∑ d ∈ Finset.Ico 1 n, levelIndicator B (heightGridLevel B A (a + 1)) d y :=
        Finset.sum_le_sum fun d _ => by linarith [(levelIndicator_mem_unit B (heightGridLevel B A (a + 1)) d
          (g.β * Real.exp (I * g.η) / w)).1]
    _ ≤ aboveThresholdCount B (heightGridLevel B A (a + 1)) y := sum_levelIndicator_le_count _ _ _ _
    _ ≤ importedProjectiveLevelBound B (heightGridLevel B A (a + 1)) y := by
        unfold importedProjectiveLevelBound
        exact_mod_cast le_max_right _ _
    _ ≤ _ := projective_bound_le_discr_factor hc hy

private theorem sum_integral_intervalKernel_le {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (hJNotMem2 : j ≤ u) (hw : 0 < w)
    (hDepthLe3 : rectangleScale B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), intervalDifferenceKernel B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => integrable_intervalKernel (B := B) (A := A) (u := u) hj hw a d
  have hswap : ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), intervalDifferenceKernel B A j u w a d μ =
      ∫ μ in Set.Ioi (0 : ℝ), ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, intervalDifferenceKernel B A j u w a d μ := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint a d).integrableOn]
  have hu : 0 < u := lt_of_lt_of_le hj hJNotMem2
  have hIntegrableDiv : IntegrableOn (fun x : ℝ => (m' : ℝ) / x) (Set.Ioc j u) := by
    have hc : ContinuousOn (fun x : ℝ => (m' : ℝ) / x) (Set.Icc j u) :=
      continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hj hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hswap]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 hIntegrableDiv).integrableOn fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · have hμ0 : 0 < μ := lt_trans hj hμ.1
          simp only [intervalDifferenceKernel, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ hμ0.le
          have hRangeDiffSum : ∀ d, ∑ a ∈ Finset.range A, (levelIndicator B (heightGridLevel B A a) d (μ / w) -
              levelIndicator B (heightGridLevel B A (a + 1)) d (μ / w)) =
              levelIndicator B (heightGridLevel B A 0) d (μ / w) - levelIndicator B (heightGridLevel B A A) d (μ / w) :=
            fun d => Finset.sum_range_sub' (fun a => levelIndicator B (heightGridLevel B A a) d (μ / w)) A
          simp_rw [hRangeDiffSum]
          calc _ ≤ ∑ d ∈ Finset.Ico 1 n, levelIndicator B (heightGridLevel B A 0) d (μ / w) :=
                Finset.sum_le_sum fun d _ => by
                  linarith [(levelIndicator_mem_unit B (heightGridLevel B A A) d (μ / w)).1]
            _ ≤ aboveThresholdCount B (heightGridLevel B A 0) (μ / w) := sum_levelIndicator_le_count _ _ _ _
            _ ≤ (rectangleScale B : ℝ) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
            _ ≤ m' := by exact_mod_cast hDepthLe3
        · simp [intervalDifferenceKernel, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        have hsub : Set.Ioc j u ⊆ Set.Ioi 0 := fun x hx => lt_trans hj hx.1
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
          ← intervalIntegral.integral_of_le hJNotMem2]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj hu, div_eq_mul_inv]

section
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}

def tileGapEnergy (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a d μ : ℝ) -
      ((tilingTower hT α a α.isLt).truncatedDifferenceProfile (iA α) d μ : ℝ)) ^ 2 / μ

private theorem tileGapEnergy_le_split (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    tileGapEnergy hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), intervalDifferenceKernel (blockParam m) (2 ^ h) (g.scaledLevel2 L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), shellSumKernel g (blockParam m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.scaledLevel2 L := mul_pos g.beta_pos (Real.exp_pos _)
  have hBounds11 := hT.hRadiusMem α α.isLt
  have hw : 0 < r α * wd := mul_pos (by linarith [hBounds11.1]) hT.hWdPos2
  have h1 := integrable_intervalKernel (B := blockParam m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 := integrable_shellSumKernel g (blockParam m) (2 ^ h) (r α * wd) L (iA α) a d
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ?_ (h1.add h2).integrableOn ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (le_of_lt hμ)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := hμ
    beta_reduce
    by_cases hNotLt4 : μ ≤ g.scaledLevel2 L
    · rw [cappedTowerProfile_eq_of_le_level hR hT hE α a d hμ0 hNotLt4]
      have hf : intervalDifferenceKernel (blockParam m) (2 ^ h) (g.scaledLevel2 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ
          = 0 := Set.indicator_of_notMem (fun h' => not_lt.2 hNotLt4 h'.1) _
      have ht : shellSumKernel g (blockParam m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 := by
        unfold shellSumKernel
        refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => ?_) _
        have hLLeI2 : L ≤ i := (Finset.mem_Ico.1 hi).1
        have hle : g.scaledLevel2 L ≤ g.β * Real.exp (i * g.η) := by
          unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hLLeI2) g.eta_pos.le)) g.beta_pos.le
        exact absurd (lt_of_le_of_lt hle h'.1) (not_lt.2 hNotLt4)
      simp [hf, ht]
    · have hStepLtMu : g.scaledLevel2 L < μ := lt_of_not_ge hNotLt4
      refine (div_le_div_of_nonneg_right (cappedTowerProfile_sq_err_pos_le hR hT hE α a hd hStepLtMu) hμ0.le).trans
        (le_of_eq ?_)
      rw [add_div, Finset.sum_div]
      congr 1
      · unfold intervalDifferenceKernel levelIndicator
        by_cases hNotMem25 : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc (g.scaledLevel2 L) _ from ⟨hStepLtMu, hNotMem25⟩)]
          simp [hNotMem25]
        · rw [Set.indicator_of_notMem (fun h' => hNotMem25 h'.2)]
          simp [hNotMem25]
      · unfold shellSumKernel
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hMem45 : μ ∈ g.windowBand i
        · rw [Set.indicator_of_mem hMem45, Set.indicator_of_mem hMem45, Pi.one_apply, one_mul]
          rfl
        · rw [Set.indicator_of_notMem hMem45, Set.indicator_of_notMem hMem45, zero_mul, zero_div]

theorem sum_tileGapEnergy_le (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), tileGapEnergy hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.scaledLevel2 L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hα := α.isLt
  have hj : 0 < g.scaledLevel2 L := mul_pos g.beta_pos (Real.exp_pos _)
  have hBounds11 := hT.hRadiusMem α hα
  have hw : 0 < r α * wd := mul_pos (by linarith [hBounds11.1]) hT.hWdPos2
  have hTSpec := hT.hWdPos2
  have hNondegE := hE.1 α hα
  have hTwelveLeM : 12 ≤ m := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast hTwelveLeM
  have hDepthLe3 : rectangleScale (blockParam m) ≤ m := by
    unfold rectangleScale blockParam
    omega
  have hLLeI : L ≤ iA α := (hT.tiles α hα).1
  have hStepLeWd : g.scaledLevel2 L ≤ wd := by
    have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ (by linarith)
    exact le_trans (le_mul_of_one_le_right hj.le hp) hR.hLowerLe
  have hJNotMem2 : g.scaledLevel2 L ≤ g.β * Real.exp (iA α * g.η) := by
    have hNondegBound := hNondegE.2.2.1
    nlinarith
  have hRatioPos : 0 < (m : ℝ) * wd / g.scaledLevel2 L := div_pos (by positivity) hj
  have hLogRatioLe : Real.log (g.β * Real.exp (iA α * g.η) / g.scaledLevel2 L) ≤
      Real.log ((m : ℝ) * wd / g.scaledLevel2 L) + 1 := by
    have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
      have h1 : Real.exp 1 = Real.exp (1 - g.η) * Real.exp g.η := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : (1 - g.η) + 1 ≤ Real.exp (1 - g.η) := Real.add_one_le_exp _
      have h3 := g.etaLe2
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hu := hNondegE.2.2.2.1
    have hle : g.β * Real.exp (iA α * g.η) / g.scaledLevel2 L ≤ (m : ℝ) * wd / g.scaledLevel2 L * Real.exp 1 := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hj.le
      calc _ ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η := hu
        _ = ((m : ℝ) * wd) * (1.3 * Real.exp g.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    calc _ ≤ Real.log ((m : ℝ) * wd / g.scaledLevel2 L * Real.exp 1) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le hj hJNotMem2) hj) hle
      _ = _ := by rw [Real.log_mul hRatioPos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hDoubleSumInt2 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      intervalDifferenceKernel (blockParam m) (2 ^ h) (g.scaledLevel2 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ ≤
      m * (Real.log ((m : ℝ) * wd / g.scaledLevel2 L) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      intervalDifferenceKernel (blockParam m) (2 ^ h) (g.scaledLevel2 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ)]
    exact (sum_integral_intervalKernel_le hj hJNotMem2 hw hDepthLe3 _).trans
      (mul_le_mul_of_nonneg_left hLogRatioLe (Nat.cast_nonneg _))
  have hDoubleSumInt : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      shellSumKernel g (blockParam m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤
      (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
    have hPerASumInt : ∀ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
        shellSumKernel g (blockParam m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤ g.η * ((m : ℝ) / 8 + 3) := by
      intro a
      simp_rw [integral_shellSumKernel, ← Finset.sum_mul]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ g.eta_pos.le
      refine (sum_shellIncrement_le g _ _ hw _ _ hLLeI).trans ?_
      have : (rectangleScale (blockParam m) : ℝ) ≤ m := by exact_mod_cast hDepthLe3
      linarith
    calc _ ≤ ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) := Finset.sum_le_sum fun a _ => hPerASumInt a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  calc _ ≤ ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m),
        ((∫ μ in Set.Ioi (0 : ℝ), intervalDifferenceKernel (blockParam m) (2 ^ h) (g.scaledLevel2 L)
            (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
          ∫ μ in Set.Ioi (0 : ℝ), shellSumKernel g (blockParam m) (2 ^ h) (r α * wd) L (iA α) a d μ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
          tileGapEnergy_le_split hR hT hE α a (Finset.mem_Ico.1 hd).1
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hDoubleSumInt2 hDoubleSumInt

end

end ZeroEstimates
