/- Reading edition
Proves nonnegativity, vanishing on the diagonal, a weighted squared triangle inequality,
the ordinary triangle inequality and definiteness for the filtration distance. Bounds the
integrated stepwise distance via Cauchy–Schwarz by the square root of mass.
-/

module

public import P.Auxiliary.S.ShiftOverlapHingeIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.FiltrationDistance
open ValuedLattice Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem filtrationDist_nonneg (x y : Filtration2 L) : 0 ≤ filtrationDist x y := Real.sqrt_nonneg _

theorem shiftOverlap_eq_zero_of_step_le {x y : Filtration2 L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : shiftOverlap x y r = 0 := by
  simp [Filtration2.shiftOverlap, ValuedLattice.rel_eq_zero_of_le (h _)]

theorem filtrationDist_self (x : Filtration2 L) : filtrationDist x x = 0 := by
  rw [filtrationDist, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) => by
    rw [shiftOverlap_eq_zero_of_step_le fun a => x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a), add_zero]]
  simp

theorem shiftOverlap_add_le2 (x y z : Filtration2 L) (r r' : ℝ) : shiftOverlap x z (r + r') ≤ shiftOverlap x y r + shiftOverlap y z r' := by
  have h2 := (integrable_rel y z r').comp_sub_right r
  unfold Filtration2.shiftOverlap
  rw [← integral_sub_right_eq_self (fun a => ValuedLattice.rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrable_rel x y r) h2]
  refine integral_mono (integrable_rel x z _) ((integrable_rel x y r).add h2) fun a => ?_
  simpa only [sub_sub] using ValuedLattice.rel_triangle (x.step a) (y.step (a - r)) (z.step (a - r - r'))

theorem integral_shiftOverlap_weighted_le (x y z : Filtration2 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), shiftOverlap x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), shiftOverlap x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), shiftOverlap y z r := by
  have key : ∀ (u v : Filtration2 L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), shiftOverlap u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), shiftOverlap u v r := fun u v c hc => by
    rw [integral_comp_mul_left_Ioi (shiftOverlap u v) 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : Filtration2 L) {c : ℝ}, 0 < c → IntegrableOn (fun r => shiftOverlap u v (c * r)) (Ioi 0) :=
    fun u v c hc => (integrableOn_Ioi_comp_mul_left_iff (shiftOverlap u v) 0 hc).2 (by
      simpa using integrableOn_pair u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrableOn_pair x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have e := shiftOverlap_add_le2 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

theorem filtrationDist_sq_weighted_le (x y z : Filtration2 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    filtrationDist x z ^ 2 ≤ s⁻¹ * filtrationDist x y ^ 2 + t⁻¹ * filtrationDist y z ^ 2 := by
  simp only [filtrationDist_sq_eq_sum_integrals]
  linarith [integral_shiftOverlap_weighted_le x y z hs ht h, integral_shiftOverlap_weighted_le z y x ht hs (by linarith)]

private theorem step_le_of_filtrationDist_eq_zero {x y : Filtration2 L} (h : filtrationDist x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2)
    (fun p => sq_nonneg _) (memLp_joint_sub x y).integrable_sq).1 (by rw [← filtrationDist_sq_eq_integral, h]; norm_num)
  have hd : jointMeasure x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp =>
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact ValuedLattice.le_of_rel_nonpos (ENNReal.ofReal_eq_zero.1 ((jointMeasure_Ici_prod_Iio x y a a).symm.trans hd))

theorem eq_of_filtrationDist_eq_zero {x y : Filtration2 L} (h : filtrationDist x y = 0) : x = y :=
  Filtration2.ext (funext fun a => le_antisymm (step_le_of_filtrationDist_eq_zero h a)
    (step_le_of_filtrationDist_eq_zero (by simpa only [filtrationDist, add_comm] using h) a))

theorem filtrationDist_triangle (x y z : Filtration2 L) : filtrationDist x z ≤ filtrationDist x y + filtrationDist y z := by
  rcases (filtrationDist_nonneg x y).eq_or_lt with h0 | ha
  · simp [eq_of_filtrationDist_eq_zero h0.symm, filtrationDist_self]
  rcases (filtrationDist_nonneg y z).eq_or_lt with h0 | hb
  · simp [eq_of_filtrationDist_eq_zero h0.symm, filtrationDist_self]
  have hab := add_pos ha hb
  have key := filtrationDist_sq_weighted_le x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  rw [inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (filtrationDist x y), sq (filtrationDist y z),
    ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [filtrationDist_nonneg x z]

theorem measurable_step_dist (x y : Filtration2 L) : Measurable fun a => dist2 (x.step a) (y.step a) := by
  simpa only [valDist_eq_rel_add_rel, sub_zero, Pi.add_def] using (measurable_shifted_step_rel x y 0).add (measurable_shifted_step_rel y x 0)

private theorem ofReal_abs_eq_ofReal_add_ofReal_neg (u : ℝ) :
    ENNReal.ofReal |u| = ENNReal.ofReal u + ENNReal.ofReal (-u) := by
  rcases le_total 0 u with h | h <;>
    simp [h, abs_of_nonneg, abs_of_nonpos, ENNReal.ofReal_of_nonpos]

theorem lintegral_step_dist_eq_joint (x y : Filtration2 L) :
    ∫⁻ a, ENNReal.ofReal (dist2 (x.step a) (y.step a)) =
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂jointMeasure x y := by
  have e1 := lintegral_shifted_step_rel x y 0
  have e2 := lintegral_shifted_step_rel y x 0
  have h0 := measurable_shifted_step_rel x y 0
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 - p.2) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  simp only [sub_zero] at e1 e2 h0
  rw [jointMeasure_swap, lintegral_map hm measurable_swap] at e2
  simp_rw [valDist_eq_rel_add_rel, ofReal_abs_eq_ofReal_add_ofReal_neg, ENNReal.ofReal_add (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _)]
  rw [lintegral_add_left h0.ennreal_ofReal, lintegral_add_left hm, e1, e2]
  simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]

theorem integrable_step_dist (x y : Filtration2 L) : Integrable fun a => dist2 (x.step a) (y.step a) := by
  exact ((integrable_rel x y 0).add (integrable_rel y x 0)).congr
    (.of_forall fun a => by simp [valDist_eq_rel_add_rel])

theorem integral_step_dist_eq_joint (x y : Filtration2 L) : ∫ a, dist2 (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointMeasure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => valDist_nonneg _ _)
      (measurable_step_dist x y).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p : ℝ × ℝ => abs_nonneg (p.1 - p.2)) (by fun_prop), lintegral_step_dist_eq_joint]

theorem integral_sq_le_mass_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω => m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

theorem integrable_step_dist_and_bound (x y : Filtration2 L) : ∫ a, dist2 (x.step a) (y.step a) ≤ √(mass2 L) * filtrationDist x y := by
  have h := integral_sq_le_mass_mul_integral_sq (memLp_joint_sub x y).norm
  simp only [Real.norm_eq_abs, sq_abs, jointMeasure_univ] at h
  rw [← filtrationDist_sq_eq_integral] at h
  rw [← Real.sqrt_sq (filtrationDist_nonneg x y), ← Real.sqrt_mul CompleteValuedLattice.total_nonneg, integral_step_dist_eq_joint]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end AuxiliaryTheory.FiltrationDistance
