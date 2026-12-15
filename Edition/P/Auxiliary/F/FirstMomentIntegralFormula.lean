/- Reading edition
Expresses the first moment of a filtration as an integral of shifted step values, deriving
integrability, monotonicity, comparison with distance, continuity at atomless points and
decay to zero.
-/

module

public import P.Auxiliary.G.GramPairingLayerCakeFormula
public import P.Auxiliary.O.OrderedFiltrationsAndSumDistributions

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

private theorem ae_eq_indicator_le_lt (x : Filtration2 L) :
    (fun a => val (x.step a) - if a ≤ 0 then mass2 L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then mass2 L else 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
  simp only [ha.le_iff_lt]

theorem integrable_val_step_sub (x : Filtration2 L) :
    Integrable fun a => val (x.step a) - if a < 0 then mass2 L else 0 := by
  have h := integrable_centered_val_inf_step (⊤ : L) x
  simp only [top_inf_eq] at h
  exact h.congr (ae_eq_indicator_le_lt x)

theorem firstMoment_eq_integral (x : Filtration2 L) :
    x.mean2 = ∫ a, (val (x.step a) - if a < 0 then mass2 L else 0) := by
  have h := inner_indicator_eq_integral (⊤ : L) x
  rw [indicator_top, inner_const_left, one_mul] at h
  rw [h, ← integral_congr_ae (ae_eq_indicator_le_lt x)]
  simp only [top_inf_eq, mass2]

theorem firstMoment_mono {x y : Filtration2 L} (h : ∀ a, x.step a ≤ y.step a) : x.mean2 ≤ y.mean2 := by
  rw [firstMoment_eq_integral, firstMoment_eq_integral]
  exact integral_mono (integrable_val_step_sub x) (integrable_val_step_sub y) fun a =>
    sub_le_sub_right (Filtration2.val_mono (h a)) _

theorem integrable_rel_step (x y : Filtration2 L) : Integrable fun a => rel (x.step a) (y.step a) := by
  refine ((integrable_val_step_sub x).norm.add (integrable_val_step_sub y).norm).mono'
    ((Antitone.measurable fun _ _ h => Filtration2.val_mono (x.anti h)).sub (Antitone.measurable
      fun _ _ h => Filtration2.val_mono (inf_le_inf (x.anti h) (y.anti h)))).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (rel_nonneg _ _)]
  split_ifs
  · rw [rel_eq_val_sup_sub]
    linarith [neg_abs_le (val (y.step a) - mass2 L), abs_nonneg (val (x.step a) - mass2 L),
      Filtration2.val_le_total (x.step a ⊔ y.step a)]
  · unfold ValuedLattice.rel
    linarith [le_abs_self (val (x.step a) - 0), abs_nonneg (val (y.step a) - 0),
      Filtration2.val_nonneg (x.step a ⊓ y.step a)]

theorem integral_rel_step_le_dist (hm : mass2 L = 1) (x y : Filtration2 L) :
    ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  rw [← integral_pos_sub_eq_integral_rel]
  have hf2 : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (jointMeasure x y) :=
    ((memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)).integrable_sq
  have bound : ∀ t > 0, ∫ p, max (p.1 - p.2) 0 ∂jointMeasure x y ≤ (dist x y ^ 2 / t + t) / 2 := by
    intro t ht
    have hg : Integrable (fun p : ℝ × ℝ => ((p.1 - p.2) ^ 2 / t + t) / 2) (jointMeasure x y) :=
      ((hf2.div_const t).add (integrable_const t)).div_const 2
    calc ∫ p, max (p.1 - p.2) 0 ∂jointMeasure x y ≤ ∫ p, ((p.1 - p.2) ^ 2 / t + t) / 2 ∂jointMeasure x y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun p => le_max_right _ _) hg
            (Eventually.of_forall fun p => ?_)
          refine max_le ?_ (by positivity)
          rw [le_div_iff₀ two_pos, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
          nlinarith [sq_nonneg (p.1 - p.2 - t)]
      _ = (dist x y ^ 2 / t + t) / 2 := by
          rw [integral_div, integral_add (hf2.div_const t) (integrable_const t), integral_div,
            integral_const, ← dist_sq_eq_integral_shiftOverlap, jointMeasure_univ, hm, one_smul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 ≤ dist x y := dist_nonneg
  have : dist x y ^ 2 / (dist x y + ε) ≤ dist x y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith [bound (dist x y + ε) (by positivity)]

theorem continuousAt_val_step_of_no_atom (x : Filtration2 L) {a : ℝ} (ha : x.extendedGroupLaw {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨continuousWithinAt_Iio_iff_Iic.mp (tendsto_val_step_left x a), ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hI : (⋂ r > a, Iio r) = Iic a := by ext; simp [forall_gt_iff_le]
  have key := tendsto_measure_biInter_gt (μ := x.extendedGroupLaw) (s := Iio) (a := a)
    (fun r _ => measurableSet_Iio.nullMeasurableSet) (fun i j _ hij => Iio_subset_Iio hij)
    ⟨a + 1, by linarith, measure_ne_top _ _⟩
  rw [hI, ← measure_congr (Iio_ae_eq_Iic' ha)] at key
  simpa only [ContinuousWithinAt, Function.comp_def, ← measureReal_def, distribution_Iio, sub_sub_cancel]
    using (tendsto_const_nhds (x := mass2 L)).sub
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key)

theorem tendsto_val_step_atTop (y : Filtration2 L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  obtain ⟨b, hb, lim⟩ :=
    ValuedLattice.down (fun n : ℕ => y.step n) (fun m n h => y.anti (Nat.cast_le.mpr h))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Filtration2.val_nonneg _⟩
  have : b = ⊥ := by
    rw [eq_bot_iff, ← y.bot]
    exact le_iInf fun a => (hb ⌈a⌉₊).trans (y.anti (Nat.le_ceil a))
  rwa [this, CompleteValuedLattice.val_bot] at lim

private theorem eq_of_le_of_val_gap_tendsto_zero {M : Type*} [Lattice M] [ValuedLattice M] {P Q : M} (h : P ≤ Q) {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → ℝ} (hu : Tendsto u l (𝓝 0))
    (hb : ∀ᶠ i in l, val Q - val P ≤ u i) : P = Q :=
  ValuedLattice.eq_of_le_of_val_le h (by linarith [ge_of_tendsto hu hb])

theorem isFiltration_comp_of_short {L' : Type*} [CompleteValuedLattice L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'}
    (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → Filtration2 L) :
    IsFiltration fun a => f fun i => (y i).step a := by
  have hs : Antitone fun a => f fun i => (y i).step a := fun a b hab => mono fun i => (y i).anti hab
  have hStepValMeasurable : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun _ _ hab => Filtration2.val_mono (hs hab)
  have hlo : ∀ U, val (f U) ≤ ∑ i, val (U i) := fun U => by
    simpa only [bot, Pi.bot_apply, CompleteValuedLattice.val_bot, sub_zero] using short U ⊥ bot_le
  have hhi : ∀ U, mass2 L' - val (f U) ≤ ∑ i, (mass2 L - val (U i)) := fun U => by
    simpa only [top, Pi.top_apply, mass2] using short ⊤ U le_top
  refine ⟨hs, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_of_le_of_val_gap_tendsto_zero (le_iInf₂ fun b hb => hs (le_of_lt hb)) (l := 𝓝[<] a)
      (u := fun b => ∑ i, (val ((y i).step b) - val ((y i).step a))) ?_
      (eventually_nhdsWithin_of_forall fun b hb => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_val_step_left (y i) a).sub_const (val ((y i).step a))
    · linarith [Filtration2.val_mono (iInf₂_le b hb : (⨅ c ∈ Iio a, f fun i => (y i).step c) ≤ _),
        short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)]
  · refine eq_of_le_of_val_gap_tendsto_zero le_top (l := atTop)
      (u := fun n : ℕ => ∑ i, (mass2 L - val ((y i).step (-n)))) ?_
      (Eventually.of_forall fun n => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_const_nhds (x := mass2 L)).sub (tendsto_val_step_neg_nat (y i))
    · have := hhi fun i => (y i).step (-n)
      unfold mass2 at *
      linarith [Filtration2.val_mono (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · refine (eq_of_le_of_val_gap_tendsto_zero bot_le (l := atTop)
      (u := fun n : ℕ => ∑ i, val ((y i).step n)) ?_ (Eventually.of_forall fun n => ?_)).symm
    · simpa using tendsto_finsetSum Finset.univ fun i _ => tendsto_val_step_atTop (y i)
    · rw [CompleteValuedLattice.val_bot]
      linarith [Filtration2.val_mono (iInf_le (fun a => f fun i => (y i).step a) n),
        hlo fun i => (y i).step n]
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).stepCondition2.norm)
      (measurable_id'.mul hStepValMeasurable).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (Filtration2.val_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((hlo _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).massCondition.norm)
      (measurable_id'.mul (measurable_const.sub hStepValMeasurable)).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Filtration2.val_le_total _))]
    exact mul_le_mul_of_nonneg_left ((hhi _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)

end Filtration2
end AuxiliaryTheory
