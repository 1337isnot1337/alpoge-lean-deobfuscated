/- Reading edition
Shows the truncated Laplace transform of a measurable bounded-variation function decays
like C/(1+|t|) uniformly along vertical lines with real part in a fixed compact interval.
-/

module

public import P.Zeta.T.TruncatedLaplaceCorrelation
public import P.Zeta.B.BoundedVariationTranslationEstimate

@[expose] public section

namespace ZetaTheory.ExplicitFormula

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem laplace_decay_on_strip {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hm : Measurable F)
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) (a1 a2 : ℝ) :
    ∃ C : ℝ, ∀ a t : ℝ, a1 ≤ a → a ≤ a2 → ‖truncatedLaplace T F (a + t * I)‖ ≤ C / (1 + |t|) := by
  set V := (eVariationOn F (Set.Icc 0 T)).toReal with hV
  set fBound := |F 0| + V with hDefA
  set A := |a1| + |a2| with hA
  set E := Real.exp (A * T) with hEEq
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hFBoundNonneg : 0 ≤ fBound := by positivity
  have hE : 0 < E := Real.exp_pos _
  have hFAbsLe : ∀ x ∈ Set.Icc 0 T, |F x| ≤ fBound := by
    intro x hx
    have e := eVariationOn.edist_le F hx (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [edist_dist] at e
    have e' : dist (F x) (F 0) ≤ V := (ENNReal.ofReal_le_iff_le_toReal hbv).1 e
    rw [Real.dist_eq] at e'
    have := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith
  have hExpLeE : ∀ a, a1 ≤ a → a ≤ a2 → ∀ u ∈ Set.Icc 0 T, Real.exp (a * u) ≤ E := by
    intro a hACondition hTCondition3 u hu
    refine Real.exp_le_exp.2 ?_
    have hAbsALe : |a| ≤ A := by
      rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        linarith [le_abs_self a2, neg_abs_le a1, abs_nonneg a1, abs_nonneg a2]
    have h1 : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu.1
    have h2 : |a| * u ≤ A * T := mul_le_mul hAbsALe hu.2 hu.1 (by positivity)
    linarith
  set K1 := fBound * E + E * V + E * (fBound * E) with hK1Eq
  have hK1 : 0 ≤ K1 := by positivity
  set C0 := fBound * E * T with hC0Def2
  have hCZeroNonneg : 0 ≤ C0 := by positivity
  set t0 := 1 + Real.pi / T with hPos12
  refine ⟨max (C0 * (1 + t0)) (2 * (Real.pi * K1)), fun a t hACondition hTCondition3 => ?_⟩
  set integrand : ℝ → ℂ := fun u => (F u : ℂ) * cexp ((a + t * I) * u) with hfNeZero2
  have hL : truncatedLaplace T F (a + t * I) = ∫ u in (0 : ℝ)..T, integrand u := rfl
  have hnorm : ∀ x v : ℝ, ‖(x : ℂ) * cexp ((a + t * I) * v)‖ = |x| * Real.exp (a * v) := by
    intro x v
    simp [Complex.norm_exp]
  have hNormBound : ∀ u ∈ Set.Icc 0 T, ‖integrand u‖ ≤ fBound * E := fun u hu => by
    rw [hfNeZero2, hnorm]
    exact mul_le_mul (hFAbsLe u hu) (hExpLeE a hACondition hTCondition3 u hu) (Real.exp_pos _).le hFBoundNonneg
  have hpos : 0 < 1 + |t| := by positivity
  rw [hL]
  by_cases ht : |t| ≤ t0
  · have h1 : ‖∫ u in (0 : ℝ)..T, integrand u‖ ≤ fBound * E * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hT.le] at hu
        exact hNormBound u (Set.Ioc_subset_Icc_self hu)
    rw [sub_zero, abs_of_pos hT] at h1
    calc ‖∫ u in (0 : ℝ)..T, integrand u‖ ≤ C0 := h1
      _ ≤ C0 * (1 + t0) / (1 + |t|) := by
        rw [le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (by linarith) hCZeroNonneg
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_left _ _
  · push_neg at ht
    have hOneLtAbsT : 1 < |t| := by
      have : 0 < Real.pi / T := div_pos Real.pi_pos hT
      linarith
    have hAbsTPos : 0 < |t| := by linarith
    obtain ⟨h, hhDef⟩ : ∃ h : ℝ, h = Real.pi / |t| := ⟨_, rfl⟩
    have hh : 0 < h := by rw [hhDef]; exact div_pos Real.pi_pos hAbsTPos
    have hhLeT : h ≤ T := by
      rw [hhDef, div_le_iff₀ hAbsTPos]
      have : Real.pi / T < |t| := by linarith
      rw [div_lt_iff₀ hT] at this
      linarith
    have hthEqPiOrNeg : t * h = Real.pi ∨ t * h = -Real.pi := by
      rcases le_or_gt 0 t with h0 | h0
      · left
        have htPos2 : 0 < t := by rwa [abs_of_nonneg h0] at hAbsTPos
        rw [hhDef, abs_of_pos htPos2, mul_div_assoc', div_eq_iff htPos2.ne']
        ring
      · right
        rw [hhDef, abs_of_neg h0, mul_div_assoc', div_eq_iff (by linarith)]
        ring
    have hm1 : cexp (-((t : ℂ) * (h : ℂ)) * I) = -1 := by
      have hc : (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) := by push_cast; ring
      rcases hthEqPiOrNeg with e | e <;> rw [hc, e] <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    set c : ℂ := cexp ((a : ℂ) * (h : ℂ)) with hcEq
    have hcEqExp : c = ((Real.exp (a * h) : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
    have key : ∀ v : ℝ, integrand v + c * integrand (v - h) = ((F v : ℂ) - F (v - h)) * cexp ((a + t * I) * v) := by
      intro v
      have e : c * cexp ((a + t * I) * ((v - h : ℝ) : ℂ)) = -cexp ((a + t * I) * v) := by
        rw [hcEq, ← Complex.exp_add,
          show (a : ℂ) * h + (a + t * I) * ((v - h : ℝ) : ℂ) = (a + t * I) * v + (-((t : ℂ) * h) * I) by
            push_cast; ring, Complex.exp_add, hm1, mul_neg_one]
      simp only [hfNeZero2]
      linear_combination (F (v - h) : ℂ) * e
    have hAEMeas : AEStronglyMeasurable integrand volume := by
      rw [hfNeZero2]
      fun_prop
    have hIntegrable : IntervalIntegrable integrand volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact Measure.integrableOn_of_bounded (M := fBound * E) measure_Icc_lt_top.ne hAEMeas
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hNormBound))
    have hShiftIntegrable : IntervalIntegrable (fun v => integrand (v - h)) volume h (T + h) := by
      have := hIntegrable.comp_sub_right h
      rwa [zero_add] at this
    have hIntLeft : IntervalIntegrable integrand volume 0 h := hIntegrable.mono_set (by
      rw [Set.uIcc_of_le hh.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl hhLeT)
    have hIntRight : IntervalIntegrable integrand volume h T := hIntegrable.mono_set (by
      rw [Set.uIcc_of_le hhLeT, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hh.le le_rfl)
    have OverlapDeterminesClass : IntervalIntegrable (fun v => integrand (v - h)) volume h T := hShiftIntegrable.mono_set (by
      rw [Set.uIcc_of_le hhLeT, Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have FibresCountable : IntervalIntegrable (fun v => integrand (v - h)) volume T (T + h) := hShiftIntegrable.mono_set (by
      rw [Set.uIcc_of_le (by linarith : T ≤ T + h), Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc hhLeT le_rfl)
    have e1 := intervalIntegral.integral_add_adjacent_intervals hIntLeft hIntRight
    have e2 := intervalIntegral.integral_add_adjacent_intervals OverlapDeterminesClass FibresCountable
    have hshift : ∫ v in h..(T + h), integrand (v - h) = ∫ u in (0 : ℝ)..T, integrand u := by
      simp only [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right]
    have hCombIntEq : ∫ v in h..T, (integrand v + c * integrand (v - h)) =
        (∫ v in h..T, integrand v) + c * ∫ v in h..T, integrand (v - h) := by
      rw [intervalIntegral.integral_add hIntRight (OverlapDeterminesClass.const_mul c), intervalIntegral.integral_const_mul]
    have hIntSplitEq : (1 + c) * ∫ u in (0 : ℝ)..T, integrand u = (∫ u in (0 : ℝ)..h, integrand u) +
        (∫ v in h..T, (integrand v + c * integrand (v - h))) + c * ∫ v in T..(T + h), integrand (v - h) := by
      linear_combination (-1 : ℂ) * e1 - hCombIntEq - c * e2 - c * hshift
    have hHeadIntBound : ‖∫ u in (0 : ℝ)..h, integrand u‖ ≤ fBound * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := fBound * E)
        (f := integrand) fun u hu => by
          rw [Set.uIoc_of_le hh.le] at hu
          exact hNormBound u ⟨hu.1.le, hu.2.trans hhLeT⟩
      rwa [sub_zero, abs_of_pos hh] at this
    have hTailIntBound : ‖∫ v in T..(T + h), integrand (v - h)‖ ≤ fBound * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h) (C := fBound * E)
        (f := fun v => integrand (v - h)) fun u hu => by
          rw [Set.uIoc_of_le (by linarith : T ≤ T + h)] at hu
          exact hNormBound (u - h) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel_left, abs_of_pos hh] at this
    have hDiffIntegrable : IntervalIntegrable (fun v => |F v - F (v - h)| * E) volume h T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hhLeT]
      refine Measure.integrableOn_of_bounded (M := 2 * fBound * E) measure_Icc_lt_top.ne
        (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_))
      intro v hWitness
      have hFvBound := abs_le.1 (hFAbsLe v ⟨by linarith [hWitness.1], hWitness.2⟩)
      have hFvSubHBound := abs_le.1 (hFAbsLe (v - h) ⟨by linarith [hWitness.1], by linarith [hWitness.2]⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : |F v - F (v - h)| ≤ 2 * fBound := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    have bM : ‖∫ v in h..T, (integrand v + c * integrand (v - h))‖ ≤ E * (h * V) := by
      calc ‖∫ v in h..T, (integrand v + c * integrand (v - h))‖ ≤ ∫ v in h..T, ‖integrand v + c * integrand (v - h)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hhLeT
        _ ≤ ∫ v in h..T, |F v - F (v - h)| * E := by
            refine intervalIntegral.integral_mono_on hhLeT (hIntRight.add (OverlapDeterminesClass.const_mul c)).norm hDiffIntegrable ?_
            intro v hWitness
            rw [key, show ((F v : ℂ) - F (v - h)) = ((F v - F (v - h) : ℝ) : ℂ) by push_cast; ring,
              hnorm]
            exact mul_le_mul_of_nonneg_left (hExpLeE a hACondition hTCondition3 v ⟨by linarith [hWitness.1], hWitness.2⟩)
              (abs_nonneg _)
        _ = (∫ v in h..T, |F v - F (v - h)|) * E := intervalIntegral.integral_mul_const _ _
        _ ≤ (h * V) * E := by
            gcongr
            exact ZetaTheory.BoundedVariationTranslation.integral_abs_sub_shift_le_mul_variation hh hhLeT hm hbv
        _ = E * (h * V) := by ring
    have hNormCLeE : ‖c‖ ≤ E := by
      rw [hcEqExp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hExpLeE a hACondition hTCondition3 h ⟨hh.le, hhLeT⟩
    have hOneLeNormOneAddC : 1 ≤ ‖1 + c‖ := by
      rw [hcEqExp, show (1 : ℂ) + ((Real.exp (a * h) : ℝ) : ℂ) = ((1 + Real.exp (a * h) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.exp_pos (a * h)]
    have hIntNormLe : ‖∫ u in (0 : ℝ)..T, integrand u‖ ≤ h * K1 := by
      have hS := mul_le_mul hNormCLeE hTailIntBound (norm_nonneg _) hE.le
      calc ‖∫ u in (0 : ℝ)..T, integrand u‖ ≤ ‖1 + c‖ * ‖∫ u in (0 : ℝ)..T, integrand u‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hOneLeNormOneAddC
        _ = ‖(1 + c) * ∫ u in (0 : ℝ)..T, integrand u‖ := (norm_mul _ _).symm
        _ ≤ ‖∫ u in (0 : ℝ)..h, integrand u‖ + ‖∫ v in h..T, (integrand v + c * integrand (v - h))‖ +
              ‖c‖ * ‖∫ v in T..(T + h), integrand (v - h)‖ := by
            rw [hIntSplitEq, ← norm_mul]
            exact norm_add₃_le
        _ ≤ fBound * E * h + E * (h * V) + E * (fBound * E * h) := by gcongr
        _ = h * K1 := by rw [hK1Eq]; ring
    have hK : 0 ≤ Real.pi * K1 := mul_nonneg Real.pi_pos.le hK1
    calc ‖∫ u in (0 : ℝ)..T, integrand u‖ ≤ h * K1 := hIntNormLe
      _ ≤ 2 * (Real.pi * K1) / (1 + |t|) := by
        rw [hhDef, div_mul_eq_mul_div, div_le_div_iff₀ hAbsTPos hpos]
        nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ |t| - 1)]
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_right _ _

end ZetaTheory.ExplicitFormula
