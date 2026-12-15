/- Reading edition
Rewrites the integrated shift overlap of two filtrations as a hinge integral against their
joint measure. Integrates over positive shifts to show the squared filtration distance
equals the second moment of the coordinate difference.
-/

module

public import P.Auxiliary.J.JointMeasureMarginalsAndMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.FiltrationDistance
open ValuedLattice Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem jointMeasure_Ici_prod_Iio (x y : Filtration2 L) (a b : ℝ) :
    jointMeasure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici, rel]

theorem measurable_shifted_step_rel (x y : Filtration2 L) (r : ℝ) :
    Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  exact (Antitone.measurable fun a b h => Filtration2.val_mono (x.anti h)).sub <| Antitone.measurable
    fun a b h => Filtration2.val_mono (inf_le_inf (x.anti h) (y.anti (by linarith)))

theorem lintegral_shifted_step_rel (x y : Filtration2 L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointMeasure x y := by
  set E : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, jointMeasure x y ((fun p => (p, a)) ⁻¹' E) := lintegral_congr fun a => by
        rw [← jointMeasure_Ici_prod_Iio]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂jointMeasure x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p => by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem memLp_joint_sub (x y : Filtration2 L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)

theorem integrable_shifted_pos_part (x y : Filtration2 L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (jointMeasure x y) :=
  (((memLp_joint_sub x y).integrable (by norm_num)).sub (integrable_const r)).pos_part

theorem ofReal_integral_shifted_posPart (x y : Filtration2 L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointMeasure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointMeasure x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrable_shifted_pos_part x y r)
    (ae_of_all _ fun _ => le_max_right _ _)]

theorem integrable_rel (x y : Filtration2 L) (r : ℝ) :
    Integrable fun a => rel (x.step a) (y.step (a - r)) :=
  ⟨(measurable_shifted_step_rel x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => rel_nonneg _ _)).2 (by simp [lintegral_shifted_step_rel, ← ofReal_integral_shifted_posPart])⟩

theorem shiftOverlap_nonneg (x y : Filtration2 L) (r : ℝ) : 0 ≤ shiftOverlap x y r :=
  integral_nonneg fun _ => rel_nonneg _ _

theorem ofReal_shiftOverlap (x y : Filtration2 L) (r : ℝ) :
    ENNReal.ofReal (shiftOverlap x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_rel x y r) (ae_of_all _ fun _ => rel_nonneg _ _)

theorem pairing_eq_of_comparable (x y : Filtration2 L) (r : ℝ) : shiftOverlap x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (shiftOverlap_nonneg x y r)
    (integral_nonneg fun p : ℝ × ℝ => le_max_right (p.1 - p.2 - r) 0),
    ofReal_shiftOverlap, lintegral_shifted_step_rel, ofReal_integral_shifted_posPart]

theorem shiftOverlap_antitone (x y : Filtration2 L) : Antitone (shiftOverlap x y) := fun r s h => by
  rw [pairing_eq_of_comparable, pairing_eq_of_comparable]
  exact integral_mono (integrable_shifted_pos_part x y s) (integrable_shifted_pos_part x y r)
    fun p => max_le_max (by linarith) le_rfl

theorem lintegral_posPart_sub_Ioi (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) => ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) => ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ => u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem integrable_posPart_sq_div_two (x y : Filtration2 L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (jointMeasure x y) :=
  (memLp_joint_sub x y).pos_part.integrable_sq.div_const 2

theorem lintegral_shiftOverlap_Ioi (x y : Filtration2 L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (shiftOverlap x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointMeasure x y) := by
  simp_rw [ofReal_shiftOverlap, lintegral_shifted_step_rel]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (integrable_posPart_sq_div_two x y) (ae_of_all _ fun _ => by positivity)]
  simp_rw [lintegral_posPart_sub_Ioi]

theorem integrableOn_pair (x y : Filtration2 L) : IntegrableOn (shiftOverlap x y) (Ioi 0) :=
  ⟨(shiftOverlap_antitone x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (shiftOverlap_nonneg x y))).2
      (by simp [lintegral_shiftOverlap_Ioi])⟩

theorem integral_shiftOverlap_Ioi (x y : Filtration2 L) :
    ∫ r in Ioi (0:ℝ), shiftOverlap x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (shiftOverlap_nonneg x y))
    (integral_nonneg fun _ => by positivity), ← lintegral_shiftOverlap_Ioi,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_pair x y) (ae_of_all _ (shiftOverlap_nonneg x y))]

theorem filtrationDist_sq_eq_sum_integrals (x y : Filtration2 L) :
    filtrationDist x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), shiftOverlap x y r) + ∫ r in Ioi (0:ℝ), shiftOverlap y x r) := by
  rw [filtrationDist, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (shiftOverlap_nonneg x y r) (shiftOverlap_nonneg y x r))),
    integral_add (integrableOn_pair x y) (integrableOn_pair y x)]

theorem filtrationDist_sq_eq_integral (x y : Filtration2 L) : filtrationDist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointMeasure x y := by
  have hneg : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (jointMeasure x y) :=
    ((memLp_snd_jointMeasure x y).sub (memLp_fst_jointMeasure x y)).pos_part.integrable_sq.div_const 2
  rw [filtrationDist_sq_eq_sum_integrals, integral_shiftOverlap_Ioi x y, integral_shiftOverlap_Ioi y x, jointMeasure_swap x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_posPart_sq_div_two x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring

end AuxiliaryTheory.FiltrationDistance
