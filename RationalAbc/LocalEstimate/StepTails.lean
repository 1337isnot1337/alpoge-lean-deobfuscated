import RationalAbc.LocalEstimate.LatticeFiltrations
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Recognizing a filtration from its tail masses

Suppose a decreasing left-continuous family in a complete valued
lattice L has the values of the upper tails of a finite measure.
Total mass totalValue L and a finite second moment suffice for a
filtration, by the layer-cake identity. The final lemmas express the
left limit of an antitone family as a countable infimum and show
that taking the infimum over smaller levels twice has no effect.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits

-- Project 11 · P.M54542 · lines 12–32
theorem integrable_mul_tail {μ : Measure ℝ} [IsFiniteMeasure μ] (int : Integrable (fun a : ℝ => a ^ 2) μ) :
    IntegrableOn (fun t => t * μ.real {a | t ≤ |a|}) (Ioi 0) := by
  have anti : Antitone fun t => μ.real {a : ℝ | t ≤ |a|} := fun s t h => measureReal_mono fun a ha => h.trans ha
  have layerCake := lintegral_rpow_eq_lintegral_meas_le_mul μ (f := fun a : ℝ => |a|) (ae_of_all _ fun a => abs_nonneg a)
    (by fun_prop) two_pos
  have fin := int.lintegral_lt_top
  simp only [Real.rpow_two, sq_abs] at layerCake
  rw [layerCake, ENNReal.mul_lt_top_iff] at fin
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (le_of_lt ht) measureReal_nonneg)).2 ?_⟩
  have e : ∫⁻ t in Ioi 0, ENNReal.ofReal (t * μ.real {a | t ≤ |a|}) =
      ∫⁻ t in Ioi 0, μ {a | t ≤ |a|} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
      norm_num
  rw [e]
  rcases fin with h | h | h
  · exact h.2
  · simp at h
  · simp [h]

-- Project 11 · P.M54542 · lines 34–61
variable {L : Type*} [CompleteValuedLattice L]

theorem isFiltration_of_Ici {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (s a)) (hm : μ.real univ = totalValue L)
    (int : Integrable (fun a : ℝ => a ^ 2) μ) : IsFiltration s := by
  have mono : Antitone fun a => val (s a) := fun a b h => ValuedLattice.val_mono (anti h)
  refine ⟨anti, left, CompleteValuedLattice.eq_top_of_total_le ?_, CompleteValuedLattice.eq_bot_of_val_nonpos ?_, ?_, ?_⟩
  · have lim := (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Ici_atBot μ)
    exact hm ▸ le_of_tendsto' lim fun a => (h a).trans_le (ValuedLattice.val_mono (le_iSup s a))
  · have lim := tendsto_measure_iInter_atTop (μ := μ) (s := fun a : ℝ => Ici a)
      (fun a => measurableSet_Ici.nullMeasurableSet) (fun a b hab => Ici_subset_Ici.2 hab) ⟨0, measure_ne_top _ _⟩
    rw [show ⋂ a : ℝ, Ici a = ∅ from eq_empty_of_forall_notMem fun b hb =>
      (lt_add_one b).not_ge (mem_iInter.1 hb (b + 1)), measure_empty] at lim
    exact ge_of_tendsto' ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim)
      fun a => (ValuedLattice.val_mono (iInf_le s a)).trans (h a).ge
  · refine (integrable_mul_tail int).mono' (measurable_id.mul mono.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (CompleteValuedLattice.val_nonneg _)), ← h]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun b hb => le_trans hb (le_abs_self b)) (le_of_lt ha)
  · have neg : IntegrableOn (fun t => -t * μ.real {a | -t ≤ |a|}) (Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun t => t * μ.real {a | t ≤ |a|})
        (by rw [neg_zero]; exact integrable_mul_tail int)
    refine neg.mono' (measurable_id.mul (measurable_const.sub mono.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (CompleteValuedLattice.val_le_total _))),
      ← h, ← hm, ← measureReal_compl measurableSet_Ici, ← neg_mul]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun b hb => ?_) (neg_nonneg.2 (le_of_lt ha))
    exact (neg_le_neg (not_le.1 (show ¬ a ≤ b from hb)).le).trans (neg_le_abs b)

-- Project 11 · P.M54542 · lines 63–74
theorem iInf_left_sequence {α : Type*} [CompleteLattice α] {s : ℝ → α} (anti : Antitone s) (a : ℝ) :
    ⨅ b ∈ Iio a, s b = ⨅ n : ℕ, s (a - 1 / (n + 1)) := by
  refine le_antisymm (le_iInf fun n => biInf_le s (mem_Iio.2 (sub_lt_self a Nat.one_div_pos_of_nat)))
    (le_iInf₂ fun b hb => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
  exact (iInf_le _ n).trans (anti (by linarith))

theorem iInf_left_twice {α : Type*} [CompleteLattice α] (s : ℝ → α) (a : ℝ) :
    ⨅ b ∈ Iio a, s b = ⨅ b ∈ Iio a, ⨅ c ∈ Iio b, s c := by
  refine le_antisymm (le_iInf₂ fun b hb => biInf_mono fun c hc => mem_Iio.2 (lt_trans (mem_Iio.1 hc) (mem_Iio.1 hb))) (le_iInf₂ fun c hc => ?_)
  obtain ⟨b, h₁, h₂⟩ := exists_between (mem_Iio.1 hc)
  exact (iInf₂_le b h₂).trans (iInf₂_le c h₁)

end RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
