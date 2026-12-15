/- Reading edition
Transfers measures on [1, p) to the circle ℝ⁄(log p)ℤ through logarithms and characterises
the logarithmic measure as the unique finite measure of mass log p invariant under scaling
by √2.
-/

module

public import P.PrimeCoordinates.N.NormalizedScalingIntoPrimeInterval

@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.LogCircle

theorem eq_volume_of_dense_rotation_invariant {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (h : ν.map (θ + ·) = ν) (h1 : ν Set.univ = ENNReal.ofReal L) : ν = volume := by
  have hp : MeasurePreserving (θ + ·) ν ν := ⟨measurable_const_add θ, h⟩
  have hm : MeasurePreserving (-θ + ·) ν ν := ⟨measurable_const_add _, by
    conv_lhs => rw [← h]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add _)]
    simp [Function.comp_def]⟩
  have hMapIntSmulTheta : ∀ n : ℤ, ν.map ((n • θ) + ·) = ν := by
    rintro (n | n)
    · simpa [add_left_iterate] using (hp.iterate n).map_eq
    · rw [negSucc_zsmul, ← smul_neg, ← add_left_iterate]; exact (hm.iterate (n + 1)).map_eq
  have hinv : ∀ g, ν.map (g + ·) = ν := by
    intro g
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    have hc : Continuous fun g => ∫ x, f (g + x) ∂ν :=
      continuous_of_dominated (bound := fun _ => ‖f‖)
        (fun g => (f.continuous.comp (continuous_const_add g)).aestronglyMeasurable)
        (fun g => ae_of_all _ fun x => f.norm_coe_le_norm _) (integrable_const _)
        (ae_of_all _ fun x => (f.continuous.comp (continuous_id.add continuous_const)))
    refine congrFun (hθ.equalizer hc continuous_const (funext fun n => ?_)) g
    simp only [Function.comp_apply]
    rw [← integral_map (measurable_const_add _).aemeasurable f.continuous.aestronglyMeasurable,
      hMapIntSmulTheta]
  have : ν.IsAddLeftInvariant := ⟨hinv⟩
  have he := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hu := congrArg (· Set.univ) he
  simp only [Measure.smul_apply, AddCircle.measure_univ, h1] at hu
  have : (ν.addHaarScalarFactor volume : ENNReal) = 1 := (ENNReal.mul_eq_right
    (by simpa using (Fact.out : 0 < L)) ENNReal.ofReal_ne_top).1 hu.symm
  rw [he, ENNReal.smul_def, this, one_smul]

variable {p : ℕ} [hp : Fact p.Prime]

instance factLogPrimePos : Fact (0 < Real.log p) := ⟨Real.log_pos one_lt_prime_cast2⟩

def logCircle (p : ℕ) (μ : ℝ) : AddCircle (Real.log p) := (Real.log μ : ℝ)

def expCircleRep (p : ℕ) [Fact p.Prime] (x : AddCircle (Real.log p)) : ℝ :=
  Real.exp (AddCircle.measurableEquivIco (Real.log p) 0 x)

omit hp in
theorem measurable_logCircle : Measurable (logCircle p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

theorem measurable_expCircleRep : Measurable (expCircleRep p) :=
  Real.measurable_exp.comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ 0).measurable)

omit hp in
theorem log_mem_fundamental_interval {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : Real.log μ ∈ Set.Ico 0 (0 + Real.log p) := by
  rw [zero_add]; exact ⟨Real.log_nonneg h.1, Real.log_lt_log (by linarith [h.1]) h.2⟩

theorem expCircleRep_logCircle {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : expCircleRep p (logCircle p μ) = μ := by
  change Real.exp (AddCircle.equivIco _ 0 (Real.log μ : AddCircle (Real.log p))) = μ
  rw [AddCircle.equivIco_coe_eq (log_mem_fundamental_interval h), Real.exp_log (by linarith [h.1])]

theorem map_expCircleRep_map_logCircle {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    (m.map (logCircle p)).map (expCircleRep p) = m := by
  rw [Measure.map_map measurable_expCircleRep measurable_logCircle]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((show ∀ᵐ x ∂m, x ∈ Set.Ico 1 (p : ℝ) from mem_ae_iff.2 h).mono
    fun μ hμ => expCircleRep_logCircle hμ)

theorem logCircle_normalized_scaling {c μ : ℝ} (hc : 0 < c) (h : 0 < μ) :
    logCircle p (liftArgumentPerm p c μ) = logCircle p c + logCircle p μ := by
  simp only [logCircle]
  rw [log_normalized_scaling (mul_pos hc h), Real.log_mul hc.ne' h.ne', ← AddCircle.coe_add, sub_eq_add_neg,
    AddCircle.coe_add _ (_ + _), add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨-⌊Real.logb p (c * μ)⌋, by simp⟩

theorem map_logMeasure_log : (logMeasure p).map Real.log = volume.restrict (Set.Ico 0 (0 + Real.log p)) := by
  ext s hs
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs, logMeasure,
    withDensity_apply _ (Real.measurable_log hs),
    Measure.restrict_restrict (Real.measurable_log hs)]
  have hLogPreimageIcoEqExpImage :
      Real.log ⁻¹' s ∩ Set.Ico 1 (p : ℝ) = Real.exp '' (s ∩ Set.Ico 0 (0 + Real.log p)) := by
    ext x; constructor
    · rintro ⟨hx, hI⟩; exact ⟨Real.log x, ⟨hx, log_mem_fundamental_interval hI⟩, Real.exp_log (by linarith [hI.1])⟩
    · rintro ⟨t, ⟨ht, hTNonneg, hTLtZeroAddLogP⟩, rfl⟩
      exact ⟨by simpa using ht, Real.one_le_exp hTNonneg,
        (Real.lt_log_iff_exp_lt (Nat.cast_pos.2 hp.out.pos)).1 (by simpa using hTLtZeroAddLogP)⟩
  have h1 (x : ℝ) : ENNReal.ofReal |Real.exp x| * ENNReal.ofReal (Real.exp x)⁻¹ = 1 := by
    simp [← ENNReal.ofReal_mul (Real.exp_pos x).le, Real.exp_ne_zero]
  rw [hLogPreimageIcoEqExpImage, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp_rw [h1, setLIntegral_one]

theorem map_logMeasure_logCircle : (logMeasure p).map (logCircle p) = volume := by
  have : logCircle p = (QuotientAddGroup.mk : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [this, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, map_logMeasure_log,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk _ 0).map_eq

omit hp in
theorem log_measure_compl_Ico_eq_zero : logMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  unfold logMeasure
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]

theorem dense_zsmul_logCircle_sqrt_two (h3 : 3 ≤ p) : DenseRange fun n : ℤ => n • logCircle p √2 := by
  simp only [logCircle]
  rw [AddCircle.denseRange_zsmul_coe_iff, Real.log_sqrt (by norm_num)]
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log p := Real.log_pos one_lt_prime_cast2
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hq' : Real.log 2 * q.den = 2 * q.num * Real.log p := by
    rw [← Rat.num_div_den q] at hq; push_cast at hq; field_simp at hq; linarith
  have hnum : 0 < q.num := by exact_mod_cast (show (0 : ℝ) < q.num by nlinarith)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum.le
  rw [ha] at hq' hnum
  have ha0 : 0 < a := by omega
  have hpe : 2 ^ q.den = p ^ (2 * a) := by
    have : Real.log ((2 : ℝ) ^ q.den) = Real.log ((p : ℝ) ^ (2 * a)) := by
      rw [Real.log_pow, Real.log_pow]; push_cast at hq' ⊢; linear_combination hq'
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity))
      (Set.mem_Ioi.2 (by positivity)) this
  have := Nat.le_of_dvd (by norm_num)
    (hp.out.dvd_of_dvd_pow (n := q.den) (hpe ▸ dvd_pow_self p (by omega)) : p ∣ 2)
  omega

theorem eq_logMeasure_of_sqrt_two_invariant (h3 : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (liftArgumentPerm p √2) = m) : m = logMeasure p := by
  have hν : (m.map (logCircle p)).map (logCircle p √2 + ·) = m.map (logCircle p) := by
    rw [Measure.map_map (measurable_const_add _) measurable_logCircle]
    conv_rhs => rw [← h, Measure.map_map measurable_logCircle (measurable_normalized_scaling _)]
    refine Measure.map_congr
      ((show ∀ᵐ x ∂m, x ∈ Set.Ico 1 (p : ℝ) from mem_ae_iff.2 h0).mono fun μ hμ => ?_)
    simp only [Function.comp_apply]
    rw [logCircle_normalized_scaling (by positivity) (by linarith [hμ.1])]
  have hMapUnivEqLogP : (m.map (logCircle p)) Set.univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply measurable_logCircle MeasurableSet.univ, Set.preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← map_expCircleRep_map_logCircle h0, eq_volume_of_dense_rotation_invariant (dense_zsmul_logCircle_sqrt_two h3) _ hν hMapUnivEqLogP, ← map_logMeasure_logCircle,
    map_expCircleRep_map_logCircle log_measure_compl_Ico_eq_zero]

end AuxiliaryTheory.PrimeCoordinates.LogCircle
