import RationalAbc.LocalEstimate.FiltrationIdentities
import RationalAbc.LocalEstimate.FiltrationApproximation
import Mathlib.Probability.Moments.Variance

/-!
# Integrating levels and combining opposite pairs

Archive P.M80717 measures a filtration by integrating the lengths of
its steps after subtracting the total length on the negative half-line.
For total length one, the integral of the one-sided discrepancy is at
most the distance. The proof passes through the positive part of the
difference under the joint law and its second moment.

A monotone operation on finitely many steps preserves the filtration
axioms if it preserves both endpoints and the drop in its value is
bounded by the sum of the input drops. Apply the bound to one-sided
limits and to the tails at both infinities.

Archive P.M33384 explains the cancellation needed to combine two
opposite pairs. It also describes how a scaled shift changes a pairing
when both arguments have the required cancellations.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Archive P.M80717
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

private theorem ae_centered_step (x : LatticeFiltration L) : (fun a => val (x.step a) - if a ≤ 0 then totalValue L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then totalValue L else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

theorem integrable_centered_step (x : LatticeFiltration L) : Integrable fun a => val (x.step a) - if a < 0 then totalValue L else 0 := by
  refine Integrable.congr ?_ (ae_centered_step x)
  simpa only [top_inf_eq, totalValue] using integrable_centered_inf_step ⊤ x

theorem firstMoment_eq_integral_centered_step (x : LatticeFiltration L) : x.firstMoment = ∫ a, (val (x.step a) - if a < 0 then totalValue L else 0) := by
  rw [← integral_congr_ae (ae_centered_step x)]
  simpa only [top_inf_eq, totalValue, indicator_top, coneInner_const, one_mul] using coneInner_indicator_eq_integral ⊤ x

theorem firstMoment_mono_of_steps {x y : LatticeFiltration L} (h : ∀ a, x.step a ≤ y.step a) : x.firstMoment ≤ y.firstMoment := by
  rw [firstMoment_eq_integral_fst x y, firstMoment_eq_integral_snd x y]
  exact integral_mono_ae (integrable_fst x y) (integrable_snd x y) (ae_fst_le_snd_of_steps h)

theorem integrable_step_rel (x y : LatticeFiltration L) : Integrable fun a => rel (x.step a) (y.step a) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => val_mono (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => val_mono (inf_le_inf (x.anti h) (y.anti h))
  refine ((integrable_centered_step x).abs.add (integrable_centered_step y).abs).mono'
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rel_nonneg _ _), Pi.add_apply]
  split_ifs with h
  · have h₁ := rel_mono_left (le_top : x.step a ≤ ⊤) (y.step a)
    rw [rel, rel, top_inf_eq] at h₁
    have h₂ := neg_le_abs (val (y.step a) - totalValue L)
    rw [rel, totalValue] at *
    linarith [abs_nonneg (val (x.step a) - val (⊤ : L))]
  · rw [rel, sub_zero, sub_zero]
    linarith [le_abs_self (val (x.step a)), abs_nonneg (val (y.step a)), val_nonneg (x.step a ⊓ y.step a)]

theorem integral_step_rel_le_dist (hm : totalValue L = 1) (x y : LatticeFiltration L) : ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  have : IsProbabilityMeasure (jointMeasure x y) := isProbabilityMeasure_iff_real.2 (by rw [jointMeasure_univ, hm])
  have mem : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointMeasure x y) := (memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)
  have var := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => |p.1 - p.2|) (jointMeasure x y)
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 _ from mem.abs)] at var
  simp only [Pi.pow_apply, sq_abs, ← dist_sq_eq_joint_integral] at var
  rw [← integral_posPart_sub_eq_integral_rel]
  calc ∫ p, max (p.1 - p.2) 0 ∂jointMeasure x y ≤ ∫ p, |p.1 - p.2| ∂jointMeasure x y :=
        integral_mono (mem.integrable one_le_two).pos_part (mem.integrable one_le_two).abs
          fun p => max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ dist x y := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) dist_nonneg)

theorem continuousAt_val_step_of_no_atom (x : LatticeFiltration L) {a : ℝ} (ha : x.distribution {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨tendsto_val_step_left x a, ?_⟩
  have lim := tendsto_measure_biInter_gt (μ := x.distribution) (a := a) (s := fun r => Icc a r)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ h => Icc_subset_Icc_right h)
    ⟨a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > a, Icc a r = {a} := by
    ext s
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    exact ⟨fun h => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).2) (h (a + 1) (by simp)).1,
      fun h r hr => ⟨h.ge, h.le.trans hr.le⟩⟩
  rw [e, ha] at lim
  have lim' : Tendsto (fun r => val (x.step a) - x.distribution.real (Icc a r)) (𝓝[>] a) (𝓝 (val (x.step a))) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (val (x.step a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim' tendsto_const_nhds (.of_forall fun r => ?_) ?_
  · rw [← distribution_Ici, ← distribution_Ici, sub_le_iff_le_add]
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
    exact (le_total r s).imp id fun h => ⟨hs, h⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using val_mono (x.anti (le_of_lt hr))

theorem tendsto_val_step_nat (y : LatticeFiltration L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  have anti : Antitone fun n : ℕ => y.step n := fun m n h => y.anti (Nat.cast_le.2 h)
  obtain ⟨b, hb, lim⟩ := ValuedLattice.down _ anti ⟨0, by rintro _ ⟨n, rfl⟩; exact val_nonneg _⟩
  have bot : b = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact (hb n).trans (y.anti hn)
  rwa [bot, CompleteValuedLattice.val_bot] at lim

theorem isFiltration_of_finite_operation {L' : Type*} [CompleteValuedLattice L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'} (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → LatticeFiltration L) :
    IsFiltration fun a => f fun i => (y i).step a := by
  have anti : Antitone fun a => f fun i => (y i).step a := fun a b h => mono fun i => (y i).anti h
  have hMeasurable : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun a b h => val_mono (anti h)
  have high : ∀ a, val (f fun i => (y i).step a) ≤ ∑ i, val ((y i).step a) := fun a => by
    simpa [bot, CompleteValuedLattice.val_bot] using short (fun i => (y i).step a) ⊥ bot_le
  have low : ∀ a, totalValue L' - val (f fun i => (y i).step a) ≤ ∑ i, (totalValue L - val ((y i).step a)) := fun a => by
    simpa only [top, totalValue, Pi.top_apply] using short ⊤ (fun i => (y i).step a) le_top
  refine ⟨anti, fun a => eq_of_le_of_val_le (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    CompleteValuedLattice.eq_top_of_total_le ?_, CompleteValuedLattice.eq_bot_of_val_nonpos ?_, ?_, ?_⟩
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_val_step_left (y i) a).sub_const (val ((y i).step a))).const_add (val (f fun i => (y i).step a))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h₁ := short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)
    have h₂ := val_mono (iInf₂_le (f := fun b (_ : b ∈ Iio a) => f fun i => (y i).step b) b hb)
    linarith
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_val_step_neg_nat (y i)).const_sub (totalValue L)).const_sub (totalValue L')
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at lim
    refine le_of_tendsto' lim fun n => ?_
    linarith [low (-n), val_mono (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · have lim := tendsto_finsetSum Finset.univ fun i _ => tendsto_val_step_nat (y i)
    rw [Finset.sum_const_zero] at lim
    exact ge_of_tendsto' lim fun n => (val_mono (iInf_le (fun a => f fun i => (y i).step a) n)).trans (high n)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrablePositive)
      (measurable_id.mul hMeasurable).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ha) (val_nonneg _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrableNegative).neg
      (measurable_id.mul (hMeasurable.const_sub _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (sub_nonneg.2 (val_le_total _))), Pi.neg_apply, ← Finset.mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (low a) (le_of_lt ha))

end LatticeFiltration
end LinearSystems
end

-- Archive P.M33384
section
open scoped NNReal
namespace LinearSystems.LatticeFiltration.IsOpposite
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {n n' m m' x z : LatticeFiltration L} (h : IsOpposite n n')
include h

theorem coneNorm_eq : coneNorm n' = coneNorm n := (opposite_formulas h).1
theorem orthogonal_of_cancels (hz : CancelsOnSteps n n' z) : IsConeOrthogonal n n' z := h.cancelsOnSteps_iff_orthogonal.1 hz
theorem cancels_of_inner_sum_nonneg (hz : 0 ≤ coneInner z n + coneInner z n') : CancelsOnSteps n n' z := (h.cancelsOnSteps_iff z).2 (le_antisymm (h.coneInner_sum_nonpos z) hz)
theorem coneInner_eq_neg (hz : CancelsOnSteps n n' z) : coneInner z n' = -coneInner z n := eq_neg_of_add_eq_zero_right (h.orthogonal_of_cancels hz)
theorem pair_scaled_shift (hx : CancelsOnSteps n n' x) (hz : CancelsOnSteps n n' z) (t : ℝ≥0) :
    coneInner z (x ⊞₂ t • n) = coneInner z x + t * coneInner z n := by
  rw [(h.smul t).pair_shift (h.smul_cancels hx t) (h.smul_cancels hz t), coneInner_smul_right]
theorem opposite_box (hm : IsOpposite m m') (h₁ : CancelsOnSteps n n' m) (h₂ : CancelsOnSteps n n' m') : IsOpposite (m ⊞₂ n) (m' ⊞₂ n') :=
  (opposite_sum h hm (h.orthogonal_of_cancels h₁) (h.orthogonal_of_cancels h₂)).1
theorem cancels_on_box_pair (hm : IsOpposite m m') (h₁ : CancelsOnSteps n n' m) (h₂ : CancelsOnSteps n n' m') (hz : CancelsOnSteps n n' z)
    (hz' : CancelsOnSteps m m' z) : CancelsOnSteps (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.opposite_box hm h₁ h₂).cancelsOnSteps_iff_orthogonal.2 ((opposite_sum h hm (h.orthogonal_of_cancels h₁) (h.orthogonal_of_cancels h₂)).2 z (h.orthogonal_of_cancels hz) (hm.orthogonal_of_cancels hz'))

end LinearSystems.LatticeFiltration.IsOpposite
end
end RationalAbcReading.LocalGeometry
end
