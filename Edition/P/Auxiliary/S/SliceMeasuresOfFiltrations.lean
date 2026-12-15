/- Reading edition
Constructs for each lattice element a finite measure on ℝ whose mass on [a,∞) is the
valuation of the element meeting the step at a. Proves monotonicity and total mass, then
builds a joint two-dimensional measure.
-/

module

public import P.Auxiliary.F.FiltrationsOnValuedLattices
import P.Auxiliary.M.MeasureFromAntitoneTailFunctions
import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.FiltrationDistance
open ValuedLattice CompleteValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem antitone_val_inf_step (S : L) (x : Filtration2 L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => ValuedLattice.val_mono (inf_le_inf_left S (x.anti h))

theorem exists_lt_val_step_lt_add2 (x : Filtration2 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := CompleteValuedLattice.tendsto_val_iInf (a := fun b : Iio a => x.step b) fun _ _ h => x.anti h
  rw [iInf_subtype'', ← x.left] at h
  obtain ⟨b, hb⟩ := (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩

theorem continuousWithinAt_val_inf_step_left (S : L) (x : Filtration2 L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, hbSpec⟩ := exists_lt_val_step_lt_add2 x a hε
  refine ⟨a - b, sub_pos.2 hb, fun {c} hc hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h2 := ValuedLattice.val_inf_sub_le_of_le S (x.anti (mem_Iic.1 hc))
  have h3 := ValuedLattice.val_mono (x.anti (show b ≤ c by linarith))
  constructor <;> linarith [antitone_val_inf_step S x (mem_Iic.1 hc)]

theorem tendsto_val_inf_step_atTop (S : L) (x : Filtration2 L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := CompleteValuedLattice.tendsto_val_iInf (a := fun a => S ⊓ x.step a)
    fun _ _ h => inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a => inf_le_right).trans x.bot.le), CompleteValuedLattice.val_bot] at h

theorem tendsto_val_inf_step_atBot (S : L) (x : Filtration2 L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := CompleteValuedLattice.isLUB_val_iSup
    (Antitone.directed_le fun _ _ h => inf_le_inf_left S (x.anti h))
  rw [← CompleteValuedLattice.inf_iSup_directed x.anti.directed_le, x.top, inf_top_eq] at hl
  exact hl.ciSup_eq ▸ tendsto_atBot_ciSup (antitone_val_inf_step S x) hl.bddAbove

theorem exists_slice_of_third_eq (x : Filtration2 L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a => val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab => by
    have := ValuedLattice.val_inf_sub_le_of_le T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  refine exists_small_invariant_covering_tails (M := val S) anti
    (fun a => (continuousWithinAt_val_inf_step_left S x a).sub (continuousWithinAt_val_inf_step_left T x a))
    (by simpa using (tendsto_val_inf_step_atTop S x).sub (tendsto_val_inf_step_atTop T x)) fun a => ?_
  linarith [CompleteValuedLattice.val_nonneg (T ⊓ x.step a), ValuedLattice.val_mono (inf_le_left : S ⊓ x.step a ≤ S)]

def slice (x : Filtration2 L) (S : L) : Measure ℝ := (exists_slice_of_third_eq x (bot_le : ⊥ ≤ S)).choose

instance (x : Filtration2 L) (S : L) : IsFiniteMeasure (slice x S) :=
  (exists_slice_of_third_eq x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_real_Ici (x : Filtration2 L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  have := (exists_slice_of_third_eq x (bot_le : ⊥ ≤ S)).choose_spec.2 a
  rwa [bot_inf_eq, CompleteValuedLattice.val_bot, sub_zero] at this

private theorem slice_Ici_eq_ofReal (x : Filtration2 L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  rw [← slice_real_Ici, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem slice_mono (x : Filtration2 L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, hRhoSpec⟩ := exists_slice_of_third_eq x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a => ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, slice_real_Ici, hRhoSpec]
  ring

theorem slice_univ (x : Filtration2 L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  refine tendsto_nhds_unique (tendsto_measure_Ici_atBot _) ?_
  simpa only [slice_Ici_eq_ofReal] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_atBot S x)

theorem exists_joint_measure (x y : Filtration2 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  have top := tendsto_val_inf_step_atBot ⊤ y
  have zero := tendsto_val_inf_step_atTop ⊤ y
  simp only [top_inf_eq] at top zero
  obtain ⟨ν, hν, hNuSpec⟩ := exists_renaming_transport (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun _ => slice_mono x le_top) (fun _ _ h => slice_mono x (y.anti h))
    (fun t ht => (slice_univ x ⊤).trans_le <| le_of_tendsto' (ENNReal.tendsto_ofReal top)
      fun b => by simpa [slice_univ] using ht b)
    fun t ht => le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal zero)
        fun b => by simpa [slice_univ] using ht b
  refine ⟨ν, hν, fun a b => ?_⟩
  obtain ⟨h1, h2⟩ := hNuSpec (Ici a) measurableSet_Ici b
  simp only [slice_Ici_eq_ofReal, inf_comm (y.step _)] at h1 h2
  have hc := (continuousWithinAt_val_inf_step_left (x.step a) y b).mono Iio_subset_Iic_self
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal hc)
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (CompleteValuedLattice.val_nonneg _)]

end AuxiliaryTheory.FiltrationDistance
