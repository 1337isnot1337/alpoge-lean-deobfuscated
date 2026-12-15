/- Reading edition
Uses a continuous, 1-periodic, bounded log defect function to show that finite measures on
[1,p) with equal mass are equal whenever one dominates the other's quadratic defect
integrals at every scale.
-/

module

public import P.PrimeCoordinates.R.RoundingLevelsAndFiniteMeasures

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime]

private def logPeriodicDefect (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2
private lemma continuous_logPeriodicDefect (hp : 1 < p) : Continuous (logPeriodicDefect p) := by
  have hs : Continuous fun y : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ y) ^ 2 := by
    fun_prop (disch := exact_mod_cast (zero_lt_one.trans hp).ne')
  exact hs.continuousOn.comp_fract'' (by simp only [Real.rpow_zero, Real.rpow_one]; ring)
private lemma logPeriodicDefect_periodic2 : Function.Periodic (logPeriodicDefect p) 1 := fun t => by simp [logPeriodicDefect]
private lemma logPeriodicDefect_bounded (hp : 1 < p) : ∃ C, ∀ t, ‖logPeriodicDefect p t‖ ≤ C :=
  let ⟨C, hC⟩ :=
    (logPeriodicDefect_periodic2.compact_of_continuous one_ne_zero (continuous_logPeriodicDefect hp)).isBounded.exists_norm_le
  ⟨C, fun t => hC _ (Set.mem_range_self t)⟩
private def averagedLogDefect (p : ℕ) (m : Measure ℝ) (u : ℝ) : ℝ := ∫ μ, logPeriodicDefect p (Real.logb p μ - u) ∂m
private lemma integral_defect_eq_sq_mul_averaged {m : Measure ℝ} (hp : 1 < p) (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ}
    (hl : 0 < l) : ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * averagedLogDefect p m (Real.logb p l) := by
  have hNonneg6 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hb1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne'
  rw [averagedLogDefect, ← integral_const_mul]
  refine integral_congr_ae ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono fun μ hμ => ?_)
  have hμ0 : 0 < μ := one_pos.trans_le hμ.1
  have hc : ((⌈Real.logb p (l / μ)⌉ : ℤ) : ℝ) =
      Real.logb p (l / μ) + Int.fract (Real.logb p μ - Real.logb p l) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ0.ne', show Real.logb p μ - Real.logb p l =
      -(Real.logb p l - Real.logb p μ) by ring, Int.floor_neg]; push_cast; ring
  dsimp only
  rw [← Real.rpow_intCast, hc, Real.rpow_add hNonneg6, Real.rpow_logb hNonneg6 hb1 (div_pos hl hμ0)]
  simp only [logPeriodicDefect]; field_simp
private lemma intervalIntegral_averaged_eq_const {m : Measure ℝ} [IsFiniteMeasure m] (hp : 1 < p) (a : ℝ) :
    ∫ u in a..a + 1, averagedLogDefect p m u = ∫ _μ, (∫ t in (0 : ℝ)..1, logPeriodicDefect p t) ∂m := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold averagedLogDefect
  rw [integral_integral_swap]
  · congr 1 with v
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left
      (fun x => logPeriodicDefect p x), show Real.logb p v - a = Real.logb p v - (a + 1) + 1 by ring,
      logPeriodicDefect_periodic2.intervalIntegral_add_eq, zero_add]
  · obtain ⟨C, hC⟩ := logPeriodicDefect_bounded hp
    refine Integrable.of_bound ?_ C (.of_forall fun _ => hC _)
    exact ((continuous_logPeriodicDefect hp).measurable.comp (by unfold Real.logb; fun_prop)).aestronglyMeasurable
private lemma averagedLogDefect_eq_of_le {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m'] (hp : 1 < p)
    (hLogSum5 : m Set.univ = m' Set.univ) (hk : ∀ u, averagedLogDefect p m u ≤ averagedLogDefect p m' u) (u : ℝ) :
    averagedLogDefect p m u = averagedLogDefect p m' u := by
  obtain ⟨C, hC⟩ := logPeriodicDefect_bounded hp
  have hc : ∀ (n : Measure ℝ) [IsFiniteMeasure n], Continuous (averagedLogDefect p n) := fun n _ =>
    continuous_of_dominated (fun u => ((continuous_logPeriodicDefect hp).measurable.comp
      (by unfold Real.logb; fun_prop)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => hC _) (integrable_const C)
      (.of_forall fun _ => (continuous_logPeriodicDefect hp).comp (continuous_const.sub continuous_id))
  set F := fun u => averagedLogDefect p m' u - averagedLogDefect p m u
  have hF : Continuous F := (hc m').sub (hc m)
  have hint : ∫ x in (u - 1 / 2)..(u - 1 / 2) + 1, F x = 0 := by
    rw [intervalIntegral.integral_sub ((hc m').intervalIntegrable _ _)
      ((hc m).intervalIntegrable _ _),
      intervalIntegral_averaged_eq_const hp, intervalIntegral_averaged_eq_const hp]
    simp [integral_const, Measure.real, hLogSum5]
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sub_nonneg.2 (hk x)) (hF.intervalIntegrable _ _),
    Set.Ioc_eq_empty_of_le (le_add_of_nonneg_right zero_le_one), Set.union_empty] at hint
  have := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hint)
    isOpen_Ioo hF.continuousOn continuousOn_const (x := u) ⟨by linarith, by linarith⟩
  simp at this; linarith

theorem measure_eq_of_defect_le {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (hm : m Set.univ = m' Set.univ) (le : ∀ l : ℝ≥0, 0 < l →
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have hNonneg6 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hPointwiseLe : ∀ u, averagedLogDefect p m u ≤ averagedLogDefect p m' u := by
    intro u
    have hpos : (0 : ℝ) < (p : ℝ) ^ u := Real.rpow_pos_of_pos hNonneg6 u
    have hh := le _ (Real.toNNReal_pos.2 hpos)
    rw [Real.coe_toNNReal _ hpos.le, integral_defect_eq_sq_mul_averaged hp h hpos, integral_defect_eq_sq_mul_averaged hp h' hpos,
      Real.logb_rpow hNonneg6 (by exact_mod_cast hp.ne')] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hpos 2)
  refine AuxiliaryTheory.PrimeCoordinates.measure_eq_of_const_profile_tests h h' fun l hl => ?_
  simp only [AuxiliaryTheory.PrimeCoordinates.GaloisWeightFamily.roundingErrorIntegral, AuxiliaryTheory.PrimeCoordinates.GaloisWeightFamily.const, AuxiliaryTheory.PrimeCoordinates.GaloisWeightFamily.geometricCeil,
    NNReal.coe_eq_zero, hl.ne', ite_false]
  rw [integral_defect_eq_sq_mul_averaged hp h (NNReal.coe_pos.2 hl), integral_defect_eq_sq_mul_averaged hp h' (NNReal.coe_pos.2 hl),
    averagedLogDefect_eq_of_le hp hm hPointwiseLe]

end AuxiliaryTheory.PrimeCoordinates
