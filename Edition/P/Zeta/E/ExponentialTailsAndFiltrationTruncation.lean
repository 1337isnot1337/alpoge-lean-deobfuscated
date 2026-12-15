/- Reading edition
Identifies the mean of a filtration law with its first moment and combines two exponential
moment bounds to control squared truncation distance.
-/

module

public import P.Zeta.P.PathApproximationStability
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.J.JointMeasureMarginalsAndMoments
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.RationalReplication

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [CompleteValuedLattice L]

theorem is_probability_measure_of_mass_eq_one (hm : mass2 L = 1) (x : Filtration2 L) : IsProbabilityMeasure x.extendedGroupLaw := by
  refine ⟨?_⟩
  have h := Filtration2.distribution_univ x
  rw [hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

theorem ae_abs_le_of_bounded (hm : mass2 L = 1) {x : Filtration2 L} {M : ℝ} (h : IsBoundedBy x M) :
    ∀ᵐ t ∂x.extendedGroupLaw, |t| ≤ M := by
  obtain ⟨hlo, hhi⟩ := h
  have hLowerTailZero : x.extendedGroupLaw (Set.Iio (-M)) = 0 := by
    have e := Filtration2.distribution_Iio x (-M)
    rw [hlo, show val (⊤ : L) = mass2 L from rfl, sub_self] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have hTailZero : ∀ a > M, x.extendedGroupLaw (Set.Ici a) = 0 := by
    intro a ha
    have e := Filtration2.distribution_Ici x a
    rw [hhi a ha, CompleteValuedLattice.val_bot] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have hUpperTailZero : x.extendedGroupLaw (Set.Ioi M) = 0 := by
    have hU : Set.Ioi M = ⋃ n : ℕ, Set.Ici (M + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    exact measure_iUnion_null fun n => hTailZero _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_union_null hLowerTailZero hUpperTailZero)
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h' | h'
  · exact Or.inr h'
  · exact Or.inl (show t < -M by linarith)

theorem integral_eq_firstMoment (x : Filtration2 L) : ∫ t, t ∂x.extendedGroupLaw = x.mean2 := by
  rw [Filtration2.degree_eq_integral_fst x x, ← Filtration2.map_fst_jointMeasure x x,
    integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable]

theorem dist_sq_truncate_le_of_exp_moments (hm : mass2 L = 1) {x : Filtration2 L} {M s K : ℝ} (hM : IsBoundedBy x M) (hs : 0 < s)
    (hp : ∫ t, Real.exp (s * t) ∂x.extendedGroupLaw ≤ K) (hn : ∫ t, Real.exp (-s * t) ∂x.extendedGroupLaw ≤ K) (T : ℝ≥0) :
    dist x (x.truncate2 T) ^ 2 ≤ M ^ 2 * (2 * K * Real.exp (-(s * T))) := by
  haveI := is_probability_measure_of_mass_eq_one hm x
  have hSupportBound := ae_abs_le_of_bounded hm hM
  rw [Filtration2.dist_truncate_sq]
  have hT : (0 : ℝ) ≤ T := T.2
  have hExpIntegrable : ∀ r : ℝ, Integrable (fun a : ℝ => Real.exp (r * a)) x.extendedGroupLaw := fun r =>
    (integrable_const (Real.exp (|r| * M))).mono'
      (by fun_prop : Measurable fun a : ℝ => Real.exp (r * a)).aestronglyMeasurable (by
        filter_upwards [hSupportBound] with a ha
        rw [Real.norm_eq_abs, Real.abs_exp]
        refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ha (abs_nonneg r))
  have hL : Integrable (fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2) x.extendedGroupLaw :=
    (integrable_const (M ^ 2)).mono' (by fun_prop : Measurable fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2).aestronglyMeasurable (by
      filter_upwards [hSupportBound] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [abs_nonneg a]) (le_trans (abs_nonneg a) ha)) 2)
  have hExcessSqAeBound : ∀ᵐ a ∂x.extendedGroupLaw, (max (|a| - (T : ℝ)) 0) ^ 2 ≤
      M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
    filter_upwards [hSupportBound] with a ha
    rcases le_or_gt (|a|) (T : ℝ) with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by positivity
      simpa using this
    · rw [max_eq_left (by linarith)]
      have h0 : 0 ≤ |a| - (T : ℝ) := by linarith
      have h1 : (|a| - (T : ℝ)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have he : Real.exp (s * |a|) ≤ Real.exp (s * a) + Real.exp (-s * a) := by
        rcases le_total 0 a with h' | h'
        · rw [abs_of_nonneg h']
          linarith [Real.exp_pos (-s * a)]
        · rw [abs_of_nonpos h', show s * -a = -s * a by ring]
          linarith [Real.exp_pos (s * a)]
      have h2 : 1 ≤ Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
        calc (1 : ℝ) ≤ Real.exp (-(s * T)) * Real.exp (s * |a|) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
          _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
      rw [mul_one] at h3
      linarith [h1, h3, show M ^ 2 * (Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a))) =
        M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) by ring]
  calc ∫ a, (max (|a| - (T : ℝ)) 0) ^ 2 ∂x.extendedGroupLaw
        ≤ ∫ a, M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) ∂x.extendedGroupLaw :=
          integral_mono_ae hL (((hExpIntegrable s).add (hExpIntegrable (-s))).const_mul _) hExcessSqAeBound
    _ = M ^ 2 * Real.exp (-(s * T)) * (∫ a, Real.exp (s * a) ∂x.extendedGroupLaw + ∫ a, Real.exp (-s * a) ∂x.extendedGroupLaw) := by
          rw [integral_const_mul, integral_add (hExpIntegrable s) (hExpIntegrable (-s))]
    _ ≤ M ^ 2 * Real.exp (-(s * T)) * (K + K) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = M ^ 2 * (2 * K * Real.exp (-(s * T))) := by ring

end ZetaTheory.RationalReplication
