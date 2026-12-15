/- Reading edition
Using the density-weighted measure a·m, shows that two finite measures on [1,p) with
matching thresholded integral tests and comparable total mass coincide, via tail
identities and a rounding error formula.
-/

module

public import P.PrimeCoordinates.G.GeometricCeilingPairScoreBounds
import P.Auxiliary.P.PositivePartIntegralsDetermineMeasures

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Closure2
open GaloisWeightFamily
private theorem ae_mem_Ico_of_compl_null {q : ℝ} {m : Measure ℝ} (h : m (Ico 1 q)ᶜ = 0) : ∀ᵐ a ∂m, a ∈ Ico 1 q :=
  ae_iff.2 h
private theorem integrable_of_continuousOn_Icc {q : ℝ} {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 q)ᶜ = 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 q)) : Integrable f m := by
  rw [← Measure.restrict_eq_self_of_ae_mem ((ae_mem_Ico_of_compl_null h).mono fun _ ha => Ico_subset_Icc_self ha)]
  exact hf.integrableOn_compact isCompact_Icc
private theorem continuousOn_inv_Icc {q : ℝ} : ContinuousOn (fun a : ℝ => a⁻¹) (Icc 1 q) :=
  continuousOn_inv₀.mono fun _ hx => (zero_lt_one.trans_le hx.1).ne'

section FiniteMeasures
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
theorem tail_sub_of_quadratic_pos_integrals (hν : Integrable (fun a => a) ν) (hν' : Integrable (fun a => a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ)
    {b : ℝ} (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have h1 := (MeasureFacts.tendsto_scaled_positivePart_diff hν b).sub (MeasureFacts.tendsto_scaled_positivePart_diff hν' b)
  have h2 : Tendsto (fun ξ : ℝ => α * (ξ⁻¹ - 2 * b) - β) atTop (𝓝 (α * (0 - 2 * b) - β)) :=
    ((tendsto_inv_atTop_zero.sub_const _).const_mul α).sub_const β
  have hb1 : 0 < b - 1 := by linarith [hb.1]
  rw [tendsto_nhds_unique (h1.congr' ?_) h2]; ring
  filter_upwards [eventually_gt_atTop (b - 1)⁻¹] with ξ hξ
  have hXiPos : 0 < ξ := (inv_pos.2 hb1).trans hξ
  have hinv : ξ⁻¹ < b - 1 := (inv_lt_comm₀ hXiPos hb1).2 hξ
  have e1 := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 hXiPos]⟩
  rw [← mul_sub, sub_sub_sub_comm, e1, e b ⟨hb.1.le, hb.2⟩]
  field_simp; ring
omit [IsFiniteMeasure ν] in
theorem tail_eq_univ_of_le_one (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ :=
  measureReal_congr (ae_eq_univ.2
    (measure_mono_null (compl_subset_compl.2 fun _ hx => hb.trans hx.1) h))
omit [IsFiniteMeasure ν] in
theorem tail_eq_zero_of_ge_upper (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : q ≤ b) : ν.real (Ici b) = 0 := by
  rw [measureReal_def, measure_mono_null (fun x (hx : x ∈ Ici b) (h2 : x ∈ Ico 1 q) =>
    not_le.2 (h2.2.trans_le hb) hx) h, ENNReal.toReal_zero]
theorem measure_eq_add_volume_of_tail_eq (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply₀ measurableSet_Ici.nullMeasurableSet]
  rcases le_total a 1 with ha | ha
  · rw [tail_eq_univ_of_le_one h ha, tail_eq_univ_of_le_one h' ha, ← tail_eq_univ_of_le_one h le_rfl,
      ← tail_eq_univ_of_le_one h' le_rfl, e 1 ⟨le_rfl, hq⟩,
      inter_eq_right.2 (show Ico 1 q ⊆ Ici a from fun _ hx => ha.trans hx.1),
      Real.volume_real_Ico, max_eq_left (sub_nonneg.2 hq)]
  have hs : Ici a ∩ Ico 1 q = Ico a q := by
    show Ici a ∩ (Ici 1 ∩ Iio q) = _
    rw [← inter_assoc, inter_eq_left.2 (Ici_subset_Ici.2 ha)]; rfl
  rw [hs, Real.volume_real_Ico]
  rcases le_total a q with ha' | ha'
  · rw [e a ⟨ha, ha'⟩, max_eq_left (sub_nonneg.2 ha')]
  · rw [tail_eq_zero_of_ge_upper h ha', tail_eq_zero_of_ge_upper h' ha', max_eq_right (sub_nonpos.2 ha')]; simp

end FiniteMeasures

def wt (m : Measure ℝ) : Measure ℝ := m.withDensity fun a => ENNReal.ofReal a
variable {p : ℕ} {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
include h
omit [IsFiniteMeasure m] in
theorem wt_compl_Ico_eq_zero : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous m _ h
theorem integrable_id_of_Ico_support : Integrable (fun a => a) m := integrable_of_continuousOn_Icc h continuousOn_id
theorem isFiniteMeasure_wt : IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (integrable_id_of_Ico_support h).2
omit [IsFiniteMeasure m] in
theorem integral_wt (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_mem_Ico_of_compl_null h).mono fun a ha => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (zero_le_one.trans ha.1)]
omit [IsFiniteMeasure m] in
theorem integral_inv_wt : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [integral_wt h, integral_congr_ae ((ae_mem_Ico_of_compl_null h).mono fun a ha =>
    mul_inv_cancel₀ (zero_lt_one.trans_le ha.1).ne')]
  simp
omit [IsFiniteMeasure m] in
theorem wt_withDensity_inv : (wt m).withDensity (fun a => (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same₀ ENNReal.measurable_ofReal.aemeasurable
    ((ae_mem_Ico_of_compl_null h).mono fun _ ha => (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le ha.1)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
theorem integrable_inv_of_Ico_support : Integrable (fun a => a⁻¹) m := integrable_of_continuousOn_Icc h continuousOn_inv_Icc
variable [Fact p.Prime]
omit h in
theorem pair_score_sq_eq_sub_pos_part {l μ : ℝ} (hl : l ∈ Icc (1 : ℝ) p) (hμ : μ ∈ Ico (1 : ℝ) p) :
    pairScore p l μ ^ 2 = ((p + 1) * l / 2 - p * μ) ^ 2 - (p + 1) * (p - 1) * (μ * max (μ - l) 0) := by
  have hp : (1 : ℝ) < p := one_lt_prime_cast2
  have hLPos : 0 < l := zero_lt_one.trans_le hl.1
  rw [pair_score_sq]
  rcases le_or_gt l μ with hLLeMu | hLLeMu
  · rw [geometricCeil_eq_scale hLPos hLLeMu (hμ.2.trans_le (le_mul_of_one_le_right (by linarith) hl.1)),
      max_eq_left (sub_nonneg.2 hLLeMu)]; ring
  · rw [eq_mul_zpow_of_mem_Ico (n := 1) hLPos (zero_lt_one.trans_le hμ.1)
      (by rw [zpow_one]; nlinarith [hl.2, hμ.1])
      (by rw [zpow_one, mul_comm]; exact mul_lt_mul_of_pos_left hLLeMu (by linarith)), zpow_one,
      max_eq_right (by linarith)]; ring
theorem const_rounding_integral_expansion {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) : (const (p := p) l).roundingErrorIntegral m =
    (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l +
      2 * p ^ 2 * ∫ a, a ∂wt m - 2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have key : ∫ μ, 2 * pairScore p ((const (p := p) l).1 μ) μ ^ 2 ∂m =
      ∫ μ, ((p + 1) ^ 2 / 2 * (l : ℝ) ^ 2 - 2 * (p + 1) * p * l * μ + 2 * p ^ 2 * (μ * μ)
        - 2 * (p + 1) * (p - 1) * (μ * max (μ - l) 0)) ∂m := by
    refine integral_congr_ae ((ae_mem_Ico_of_compl_null h).mono fun μ hμ => ?_)
    change 2 * pairScore p (l : ℝ) μ ^ 2 = _
    rw [pair_score_sq_eq_sub_pos_part hl hμ]; ring
  have hWeightMassEqIntegral : (wt m).real univ = ∫ a, a ∂m := by simpa using integral_wt h fun _ => (1 : ℝ)
  rw [rounding_integral_eq_score_integral, key, integral_wt h, integral_wt h, hWeightMassEqIntegral, integral_sub, integral_add, integral_sub,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [smul_eq_mul]; ring
  all_goals exact integrable_of_continuousOn_Icc h (Continuous.continuousOn (by fun_prop))
include h'
variable (e : ∀ l : ℝ≥0, 0 < l → (const (p := p) l).roundingErrorIntegral m = (const (p := p) l).roundingErrorIntegral m')
include e
theorem wt_tail_eq_of_const_tests {b : ℝ} (hb : b ∈ Icc (1 : ℝ) p) : (wt m).real (Ici b) =
    (wt m').real (Ici b) + (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) * (p - b) := by
  have hp : (1 : ℝ) < p := one_lt_prime_cast2
  have h1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp).ne'
  have h2 : (p : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (p : ℝ) ≠ 0 := by positivity
  have := isFiniteMeasure_wt h; have := isFiniteMeasure_wt h'
  have d : ∀ l ∈ Icc 1 (p : ℝ), ∫ a, max (a - l) 0 ∂wt m - ∫ a, max (a - l) 0 ∂wt m' =
      (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)) * l ^ 2 +
      -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)) * l +
      p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1)) := by
    intro l hl
    have hc := Real.coe_toNNReal l (zero_le_one.trans hl.1)
    have E := e l.toNNReal (Real.toNNReal_pos.2 (by linarith [hl.1]))
    rw [const_rounding_integral_expansion h (by rwa [hc]), const_rounding_integral_expansion h' (by rwa [hc]), hc] at E
    linear_combination (norm := skip) (-1 / (2 * ((p : ℝ) + 1) * (p - 1))) * E
    field_simp; ring
  have s := fun {b} hb => tail_sub_of_quadratic_pos_integrals (integrable_of_continuousOn_Icc (wt_compl_Ico_eq_zero h) continuousOn_id)
    (integrable_of_continuousOn_Icc (wt_compl_Ico_eq_zero h') continuousOn_id) d (b := b) hb
  have hP := s ⟨hp, le_rfl⟩
  rw [tail_eq_zero_of_ge_upper (wt_compl_Ico_eq_zero h) le_rfl, tail_eq_zero_of_ge_upper (wt_compl_Ico_eq_zero h') le_rfl] at hP
  rcases hb.1.eq_or_lt with rfl | hb1
  · rw [tail_eq_univ_of_le_one (wt_compl_Ico_eq_zero h) le_rfl, tail_eq_univ_of_le_one (wt_compl_Ico_eq_zero h') le_rfl]
    linear_combination (norm := skip) (-((p : ℝ) - 1) / p) * hP
    field_simp; ring
  · linear_combination (norm := skip) s ⟨hb1, hb.2⟩ - hP
    field_simp; ring
theorem measure_eq_of_tests_of_mass_le (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have hp : (1 : ℝ) < p := one_lt_prime_cast2
  have h1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp).ne'
  have := isFiniteMeasure_wt h; have := isFiniteMeasure_wt h'
  have c0 : 0 ≤ (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by linarith)
  have E := measure_eq_add_volume_of_tail_eq (by linarith) (wt_compl_Ico_eq_zero h) (wt_compl_Ico_eq_zero h') _ fun b hb => by
    rw [Real.coe_toNNReal _ c0]; exact wt_tail_eq_of_const_tests h h' e hb
  have M := congrArg (fun κ => ∫ a, a⁻¹ ∂κ) E
  rw [integral_inv_wt h, integral_add_measure (integrable_of_continuousOn_Icc (wt_compl_Ico_eq_zero h') continuousOn_inv_Icc)
    ((continuousOn_inv_Icc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self).smul_measure_nnreal,
    integral_inv_wt h', integral_smul_nnreal_measure, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hp.le, integral_inv_of_pos one_pos (by linarith), div_one,
    NNReal.smul_def, Real.coe_toNNReal _ c0, smul_eq_mul] at M
  have L := Real.lt_log_one_add_of_pos (sub_pos.2 hp)
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at L
  have hD : (m.real univ - m'.real univ) * (Real.log p * (p - 1 + 2) - 2 * (p - 1)) = 0 := by
    linear_combination (norm := skip) (-2 * ((p : ℝ) - 1)) * M
    field_simp; ring
  have hD : m.real univ = m'.real univ := by rcases mul_eq_zero.1 hD with h0 | h0 <;> linarith
  rw [hD, sub_self, mul_zero, zero_div, Real.toNNReal_zero, zero_smul, add_zero] at E
  rw [← wt_withDensity_inv h, E, wt_withDensity_inv h']
theorem measure_eq_of_const_profile_tests : m = m' :=
  (le_total _ _).elim (measure_eq_of_tests_of_mass_le h h' e) fun hle =>
    (measure_eq_of_tests_of_mass_le h' h (fun l hl => (e l hl).symm) hle).symm

end AuxiliaryTheory.PrimeCoordinates.Closure2
