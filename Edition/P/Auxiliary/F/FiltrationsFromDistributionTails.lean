/- Reading edition
Proves tail convergence lemmas for finite measures on the reals, constructs a filtration
from an antitone family matching a square integrable distribution, and characterizes
splittings of lattice elements over disjoint pairs via valuations.
-/

module

public import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MeasureFiltrations
variable {L : Type*} [CompleteValuedLattice L]

section Preliminaries3
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

private theorem tendsto_measureReal_iInter_antitone {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (anti : Antitone s) :
    Tendsto (fun n => ρ.real (s n)) atTop (𝓝 (ρ.real (⋂ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hs n).nullMeasurableSet) anti ⟨0, measure_ne_top ρ _⟩)

theorem tendsto_measureReal_Ici_from_left (a : ℝ) :
    Tendsto (fun n : ℕ => ρ.real (Ici (a - 1 / (n + 1)))) atTop (𝓝 (ρ.real (Ici a))) := by
  have e : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) = Ici a := by
    ext x
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun hx => not_lt.1 fun hlt => ?_,
      fun hx n => (sub_le_self a Nat.one_div_pos_of_nat.le).trans hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [hx n]
  have h := tendsto_measureReal_iInter_antitone (ρ := ρ) (fun _ => measurableSet_Ici) fun m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  rwa [e] at h

theorem tendsto_measureReal_Ici_nat_zero : Tendsto (fun n : ℕ => ρ.real (Ici (n : ℝ))) atTop (𝓝 0) := by
  have e : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (exists_nat_gt x).elim fun n hn => (mem_iInter.1 hx n).not_gt hn
  have h := tendsto_measureReal_iInter_antitone (ρ := ρ) (fun _ => measurableSet_Ici) fun m n hmn =>
    Ici_subset_Ici.2 (Nat.cast_le.2 hmn)
  rwa [e, measureReal_empty] at h

theorem tendsto_measureReal_Ici_neg_nat :
    Tendsto (fun n : ℕ => ρ.real (Ici (-n : ℝ))) atTop (𝓝 (ρ.real univ)) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp <| (tendsto_measure_Ici_atBot ρ).comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

private theorem integrable_on_mul_abs_tail_of_mem_lp_two (h : MemLp (fun a : ℝ => a) 2 ρ) :
    IntegrableOn (fun t => t * ρ.real {a | t ≤ |a|}) (Ioi 0) := by
  have fin : ∫⁻ a, ENNReal.ofReal (|a| ^ (2 : ℝ)) ∂ρ ≠ ∞ := by
    simpa only [Real.rpow_two, sq_abs] using h.integrable_sq.lintegral_lt_top.ne
  rw [lintegral_rpow_eq_lintegral_meas_le_mul ρ (.of_forall fun a => abs_nonneg a)
    measurable_abs.aemeasurable two_pos] at fin
  have hTailMeasureMeasurable : Measurable fun t => ρ {a | t ≤ |a|} :=
    Antitone.measurable fun s t hst => measure_mono fun a (ha : t ≤ |a|) => hst.trans ha
  refine (integrable_toReal_of_lintegral_ne_top (hTailMeasureMeasurable.mul (by fun_prop)).aemeasurable
    fun h' => fin (ENNReal.mul_eq_top.2 (.inl ⟨by simp, h'⟩))).congr
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_))
  norm_num [ENNReal.toReal_mul, measureReal_def, ht.le, mul_comm]
end Preliminaries3

private theorem integrableOn_Iio_of_reflected_Ioi {v : ℝ → ℝ} (h : IntegrableOn (fun t => v (-t)) (Ioi 0)) :
    IntegrableOn v (Iio 0) := by
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp_rw [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  exact h

theorem isFiltration_of_measure_tail {s : ℝ → L} (anti : Antitone s) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : MemLp (fun a : ℝ => a) 2 ρ) (hWitness : ∀ a, val (s a) = ρ.real (Ici a))
    (hm : mass2 L = ρ.real univ) :
    IsFiltration s := by
  have hmeas : Measurable fun a => val (s a) :=
    Antitone.measurable fun a b hab => ValuedLattice.val_mono (anti hab)
  have tail := integrable_on_mul_abs_tail_of_mem_lp_two hρ
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ValuedLattice.eq_of_le_of_val_le (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [hWitness a]
    exact ge_of_tendsto' (tendsto_measureReal_Ici_from_left a) fun n => (ValuedLattice.val_mono
      (iInf₂_le (a - 1 / ((n : ℝ) + 1)) (sub_lt_self a Nat.one_div_pos_of_nat))).trans (hWitness _).le
  · refine CompleteValuedLattice.eq_top_of_total_le ?_
    rw [hm]
    exact le_of_tendsto' tendsto_measureReal_Ici_neg_nat fun n =>
      (hWitness _).symm.le.trans (ValuedLattice.val_mono (le_iSup s _))
  · exact CompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto' tendsto_measureReal_Ici_nat_zero fun n =>
      (ValuedLattice.val_mono (iInf_le s _)).trans (hWitness _).le)
  ·
    refine Integrable.mono tail (measurable_id.mul hmeas).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [hWitness, norm_mul, norm_mul, Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono fun x (hx : a ≤ x) => hx.trans (le_abs_self x)) (norm_nonneg _)
  ·
    have hW : IntegrableOn (fun a => -a * ρ.real {x | -a ≤ |x|}) (Iio 0) :=
      integrableOn_Iio_of_reflected_Ioi (by simpa only [neg_neg] using tail)
    refine Integrable.mono hW (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [hm, hWitness, ← measureReal_compl measurableSet_Ici, norm_mul, norm_mul, norm_neg,
      Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun x (hx : ¬ a ≤ x) =>
      (neg_le_neg (not_le.1 hx).le).trans (neg_le_abs x)) (norm_nonneg _)

private theorem val_inf_sup_inf_of_disjoint {A B : L} (h : Disjoint A B) (S : L) :
    val (S ⊓ A ⊔ S ⊓ B) = val (S ⊓ A) + val (S ⊓ B) := by
  have := ValuedLattice.val_sup_add_val_inf2 (S ⊓ A) (S ⊓ B)
  rwa [(h.mono inf_le_right inf_le_right).eq_bot, CompleteValuedLattice.val_bot, add_zero] at this

theorem val_inf_add_le_of_disjoint {A B : L} (h : Disjoint A B) (S : L) :
    val (S ⊓ A) + val (S ⊓ B) ≤ val (S ⊓ (A ⊔ B)) :=
  (val_inf_sup_inf_of_disjoint h S).symm.le.trans
    (ValuedLattice.val_mono (sup_le (inf_le_inf_left S le_sup_left) (inf_le_inf_left S le_sup_right)))

theorem eq_sup_iff_val_le {A B : L} (h : Disjoint A B) (S : L) :
    S = S ⊓ A ⊔ S ⊓ B ↔ val S ≤ val (S ⊓ A) + val (S ⊓ B) :=
  ⟨fun e => (congrArg val e).le.trans (val_inf_sup_inf_of_disjoint h S).le, fun hle =>
    (ValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) (by rwa [val_inf_sup_inf_of_disjoint h S])).symm⟩

theorem split_inf_of_split {A B S T : L} (h : Disjoint A B) (hS : S = S ⊓ A ⊔ S ⊓ B)
    (hT : T = T ⊓ A ⊔ T ⊓ B) :
    S ⊓ T = S ⊓ T ⊓ A ⊔ S ⊓ T ⊓ B := by
  rw [eq_sup_iff_val_le h]
  have hValInfA := ValuedLattice.val_inf_add_le_val_inf_sup A S T
  have hValInfB := ValuedLattice.val_inf_add_le_val_inf_sup B S T
  simp only [inf_comm A, inf_comm B] at hValInfA hValInfB
  linarith [(eq_sup_iff_val_le h S).1 hS, (eq_sup_iff_val_le h T).1 hT, val_inf_add_le_of_disjoint h (S ⊔ T),
    ValuedLattice.val_mono (inf_le_left : (S ⊔ T) ⊓ (A ⊔ B) ≤ S ⊔ T), ValuedLattice.val_sup_add_val_inf2 S T]

end AuxiliaryTheory.MeasureFiltrations
