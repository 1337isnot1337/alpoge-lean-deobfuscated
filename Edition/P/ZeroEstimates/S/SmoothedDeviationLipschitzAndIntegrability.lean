/- Reading edition
Proves Lipschitz continuity on [0, ∞) for smoothed deviations and the smoothed kernel
transform, establishes a tail-domination integrability criterion, and deduces
exponentially weighted deviation integrability from a share kernel bound over log-dense
moduli.
-/

module

public import P.ZeroEstimates.B.BoxKernelGapFromShareKernelBound
public import P.ZeroEstimates.S.SmoothedDeviationShiftBound
public import P.ZeroEstimates.P.PointwiseDecayFromLipschitzIntegrability
public import P.ZeroEstimates.E.ExponentialConvergenceFromLogShifts
public import P.ZeroEstimates.I.IntegratedPrimeErrorLaplaceFormula
public import P.ZeroEstimates.E.ExponentialTailFromStepIncrementBound
public import P.ZeroEstimates.L.LaplaceTransformHalfPlaneDerivatives

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

theorem exists_lipschitzOn_smoothedDeviation {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (smoothedDeviation a α) (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_integratedDeviation ha ha' hα hα'
  exact lipschitz_on_exp_kernel_sum (fun k => by fin_cases k <;> norm_num) hL

theorem exists_lipschitzOn_smoothedKernel :
    ∃ L : NNReal, LipschitzOnWith L smoothedKernelTransform (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_on_prime_integral
  exact lipschitz_on_exp_kernel_sum (fun k => by fin_cases k <;> norm_num) hL

theorem integrableOn_Ioi_of_eventually_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : IntegrableOn g (Set.Ioi 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : ∀ t ≥ t₀, ‖f t‖ ≤ g t) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine Integrable.mono' (hg.mono_set (Set.Ioi_subset_Ioi ht₀))
      ((hf.mono fun t ht => ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact le_of_lt (lt_of_le_of_lt ht₀ ht)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hle t (le_of_lt ht)

theorem exists_exp_integrable_smoothedDev {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hAdmissible36 : isShareSystem sh) {𝒬 : Set ℕ} (hEtaPos11 : isLogDenseModuli 𝒬) {δ : ℝ} (hδ : 0 < δ) (hOneLePairDegree : δ ≤ 1 / 2)
    (h : shareKernelBound sh 𝒬 δ) (c : Γ) :
    ∃ ℓ : ℝ, ∀ σ < δ, IntegrableOn
      (fun t => |smoothedDeviation (sh c) (1 / Fintype.card Γ) t - ℓ| * rexp (σ * t))
        (Set.Ioi 0) := by
  classical
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact hn1
  set S : Γ → ℝ → ℝ := fun c => smoothedDeviation (sh c) (1 / Fintype.card Γ) with hSEq3
  set E := smoothedDeviation (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 with hE
  choose approxFun hApproxSpec8 using fun c => exists_lipschitzOn_smoothedDeviation (hAdmissible36.1 c) (hAdmissible36.apply_le_one2 c) hα hα'
  obtain ⟨hFirstCond, hSecondCond⟩ := exists_lipschitzOn_smoothedKernel
  have hPreliminary := boxKernelGap_of_shareKernelBound hAdmissible36 hEtaPos11 hδ hOneLePairDegree h
  obtain ⟨ell, hEll⟩ := exists_exp_integrable_smoothedKernel hδ hOneLePairDegree hPreliminary
  obtain ⟨C₀, hC₀⟩ := exp_decay_of_lipschitz_integrable hSecondCond (by linarith : (0 : ℝ) ≤ δ / 2)
    (hEll (δ / 2) (by linarith))
  obtain ⟨m, C₁, hC₁⟩ := smoothedDeviation_limit_of_fin_supp (fun p => (hAdmissible36.residual_share_bounds p).1)
    (fun p => (hAdmissible36.residual_share_bounds p).2) hAdmissible36.residual_share_support_finite
  have hT : ∀ t, 0 ≤ t → ∑ c, S c t = smoothedKernelTransform t - E t := fun t ht => by
    rw [transform_eq_share_deviations_add_residual hAdmissible36 ht]
    ring
  have hSumErrorBound : ∀ t, 1 ≤ t →
      |∑ c, S c t - (ell - m)| ≤ |smoothedKernelTransform t - ell| + |C₁| * (t * rexp (-t)) := by
    intro t ht
    rw [hT t (by linarith)]
    have h2 := hC₁ t ht
    have h3 : C₁ * t * rexp (-t) ≤ |C₁| * (t * rexp (-t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc |smoothedKernelTransform t - E t - (ell - m)| = |(smoothedKernelTransform t - ell) - (E t - m)| := by
          ring_nf
      _ ≤ |smoothedKernelTransform t - ell| + |E t - m| := abs_sub _ _
      _ ≤ |smoothedKernelTransform t - ell| + |C₁| * (t * rexp (-t)) := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ t, 1 ≤ t → |∑ c, S c t - (ell - m)| ≤ C₂ * rexp (-(δ / 4) * t) := by
    refine ⟨|C₀| + |C₁| * (1 / (1 - δ / 4)), fun t ht => (hSumErrorBound t ht).trans ?_⟩
    have h1 := hC₀ t (by linarith)
    have a1 : C₀ * rexp (-(δ / 2 / 2) * t) ≤ |C₀| * rexp (-(δ / 4) * t) := by
      rw [show δ / 2 / 2 = δ / 4 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h3 : t * rexp (-t) ≤ 1 / (1 - δ / 4) * rexp (-(δ / 4) * t) := by
      have hm := LaplaceTheory.mul_exp_neg_le (δ := 1 - δ / 4) (t := t) (by linarith)
      have e : rexp (-t) = rexp (-(1 - δ / 4) * t) * rexp (-(δ / 4) * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    have a2 : |C₁| * (t * rexp (-t)) ≤ |C₁| * (1 / (1 - δ / 4)) * rexp (-(δ / 4) * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [a1, a2, h1]
  obtain ⟨A, hA1, hASpec⟩ := shareKernelBound.smoothedDeviation_diff_le hAdmissible36 (by linarith) h
  have hshift : ∀ c, ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S c (t + Real.log q) - S c t| ≤ C * rexp (-(δ / 4) * t) := by
    intro c B
    obtain ⟨C, hC⟩ := hASpec B
    refine ⟨|C| * Fintype.card Γ + 2 * |C₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht hTOneLe q hq hQLower11 hQUpper10
    have hLogQNonneg : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have hUniformAtQ := fun c' => ht q hq hQLower11 hQUpper10 c'
    have hExpNegDeltaLeQuarter : rexp (-δ * t) ≤ rexp (-(δ / 4) * t) := Real.exp_le_exp.2 (by nlinarith)
    have hShiftedExpLe : rexp (-(δ / 4) * (t + Real.log q)) ≤ rexp (-(δ / 4) * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hBoundsAtT := abs_le.1 (hC₂ t hTOneLe)
    have hBoundsAtTAddLogQ := abs_le.1 (hC₂ (t + Real.log q) (by linarith))
    have hCardLePrime := Finset.add_sum_erase Finset.univ
      (fun c' => S c' (t + Real.log q) - S c' t) (Finset.mem_univ c)
    have hsum : ∑ c', (S c' (t + Real.log q) - S c' t) =
        (∑ c', S c' (t + Real.log q) - (ell - m)) - (∑ c', S c' t - (ell - m)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hErasedSumBound : ∑ c' ∈ Finset.univ.erase c, (S c' (t + Real.log q) - S c' t) ≤
        Fintype.card Γ * (|C| * rexp (-δ * t)) := by
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => (hUniformAtQ c').trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        _ ≤ ∑ _c' : Γ, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have f1 : C₂ * rexp (-(δ / 4) * t) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have f2 : C₂ * rexp (-(δ / 4) * (t + Real.log q)) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hShiftedExpLe (abs_nonneg _))
    have hCardScaledExpLe : Fintype.card Γ * (|C| * rexp (-δ * t)) ≤
        |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have := mul_le_mul_of_nonneg_left hExpNegDeltaLeQuarter (mul_nonneg (abs_nonneg C) hn.le)
      linarith
    have hCExpLe : C * rexp (-δ * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have g1 : C * rexp (-δ * t) ≤ |C| * rexp (-(δ / 4) * t) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hExpNegDeltaLeQuarter (abs_nonneg _))
      have g2 : |C| * rexp (-(δ / 4) * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
        have := mul_le_mul_of_nonneg_left hn1 (mul_nonneg (abs_nonneg C) (Real.exp_pos (-(δ / 4) * t)).le)
        linarith
      linarith
    have hc' := hUniformAtQ c
    rw [abs_le]
    constructor
    · nlinarith [hCardLePrime, hsum, hErasedSumBound, f1, f2, hCardScaledExpLe, hBoundsAtT, hBoundsAtTAddLogQ]
    · nlinarith [hc', hCExpLe, abs_nonneg C₂, Real.exp_pos (-(δ / 4) * t)]
  have hlim : ∀ c, ∃ ℓ : ℝ, Tendsto (S c) atTop (𝓝 ℓ) := by
    intro c
    obtain ⟨ℓ, _, hℓ, _⟩ := exp_convergence_of_log_shift_bounds (hApproxSpec8 c) hEtaPos11 (by linarith : (0 : ℝ) < A)
      (by linarith : (0 : ℝ) < δ / 4) (hshift c)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using hlim
  have hEventualEllSubSLe : ∀ c, ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ℓ c - S c t ≤ D * rexp (-δ * t) := by
    intro c
    obtain ⟨B, hB⟩ := hEtaPos11.eventually_exists_between_rpow (by linarith : (0 : ℝ) < A)
    obtain ⟨C, hC⟩ := hASpec B
    refine eventually_sub_le_exp_of_step_bound (C := C) hδ (Real.log_pos one_lt_two) (hℓ c) ?_
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)]
      with t hExistsQ hShiftSpec10 hTOneLe
    obtain ⟨q, hq, hQLower11, hQUpper10⟩ := hExistsQ
    have eA : rexp t ^ A = rexp (A * t) := by rw [← Real.exp_mul, mul_comm]
    have eB : rexp t ^ B = rexp (B * t) := by rw [← Real.exp_mul, mul_comm]
    rw [eA] at hQLower11
    rw [eB] at hQUpper10
    refine ⟨t + Real.log q, ?_, hShiftSpec10 q hq hQLower11 hQUpper10 c⟩
    have h2 : (2 : ℝ) ≤ q := by
      have := Real.add_one_le_exp (A * t)
      nlinarith
    have := Real.log_le_log (by norm_num) h2
    linarith
  choose D hD using hEventualEllSubSLe
  have hSumSTendsto : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (∑ c, ℓ c)) :=
    tendsto_finsetSum _ fun c _ => hℓ c
  have hScaledExpTendstoZero : Tendsto (fun t : ℝ => C₂ * rexp (-(δ / 4) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(δ / 4) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₂
  have hSumTendsto : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (ell - m)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hScaledExpTendstoZero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.dist_eq]
    exact hC₂ t ht
  have hSumEllEq : ∑ c, ℓ c = ell - m := tendsto_nhds_unique hSumSTendsto hSumTendsto
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (Filter.eventually_all.2 hD)
  set sumAbsD := ∑ c, |D c| with hSumEq31
  have hSumAbsDNonneg : 0 ≤ sumAbsD := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∀ t ≥ max t₁ 1, |S c t - ℓ c| ≤
      |smoothedKernelTransform t - ell| + |C₁| * (t * rexp (-t)) + sumAbsD * rexp (-δ * t) := by
    intro t ht
    have hTOneLe : t₁ ≤ t := le_trans (le_max_left _ _) ht
    have hOneLeT : 1 ≤ t := le_trans (le_max_right _ _) ht
    have hEstimateAtT := ht₁ t hTOneLe
    have hab : ∀ c', D c' * rexp (-δ * t) ≤ |D c'| * rexp (-δ * t) := fun c' =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have hle : |D c| * rexp (-δ * t) ≤ sumAbsD * rexp (-δ * t) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun c' _ => abs_nonneg (D c')) (Finset.mem_univ c))
        (Real.exp_pos _).le
    have hCardLePrime := Finset.add_sum_erase Finset.univ (fun c' => S c' t - ℓ c') (Finset.mem_univ c)
    have hsum : ∑ c', (S c' t - ℓ c') = ∑ c', S c' t - (ell - m) := by
      rw [Finset.sum_sub_distrib, hSumEllEq]
    have hErasedSumBound : -(∑ c' ∈ Finset.univ.erase c, (S c' t - ℓ c')) ≤ sumAbsD * rexp (-δ * t) := by
      rw [← Finset.sum_neg_distrib]
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => by linarith [hEstimateAtT c', hab c']
        _ ≤ ∑ c' : Γ, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = sumAbsD * rexp (-δ * t) := by rw [hSumEq31, Finset.sum_mul]
    have hAbsBoundsAtT := abs_le.1 ((hSumErrorBound t hOneLeT).trans le_rfl)
    have hk := abs_nonneg (smoothedKernelTransform t - ell)
    have hAbsCMulTExpNonneg : 0 ≤ |C₁| * (t * rexp (-t)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [abs_le]
    constructor
    · linarith [hEstimateAtT c, hab c, hle]
    · linarith [hAbsBoundsAtT.2, hErasedSumBound, hCardLePrime, hsum]
  refine ⟨ℓ c, fun σ hσ => ?_⟩
  have hcont : ContinuousOn (fun t => |S c t - ℓ c| * rexp (σ * t)) (Set.Ici 0) :=
    (((hApproxSpec8 c).continuousOn.sub continuousOn_const).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hσ1 : 0 < 1 - σ := by linarith
  have hg : IntegrableOn (fun t => |smoothedKernelTransform t - ell| * rexp (σ * t) +
      |C₁| * (t * rexp (-((1 - σ) * t))) + sumAbsD * rexp (-(δ - σ) * t)) (Set.Ioi 0) :=
    ((hEll σ hσ).add ((integrable_on_mul_exp_neg_mul hσ1).const_mul _)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul _)
  refine integrableOn_Ioi_of_eventually_le hcont hg (le_trans zero_le_one (le_max_right t₁ 1))
    fun t ht => ?_
  have hb := hbound t ht
  have e1 : t * rexp (-t) * rexp (σ * t) = t * rexp (-((1 - σ) * t)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : rexp (-δ * t) * rexp (σ * t) = rexp (-(δ - σ) * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos := Real.exp_pos (σ * t)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hpos]
  have := mul_le_mul_of_nonneg_right hb hpos.le
  calc |S c t - ℓ c| * rexp (σ * t) ≤
      (|smoothedKernelTransform t - ell| + |C₁| * (t * rexp (-t)) + sumAbsD * rexp (-δ * t)) * rexp (σ * t) :=
        this
    _ = _ := by
      rw [add_mul, add_mul, mul_assoc |C₁|, e1, mul_assoc sumAbsD, e2]

end ZeroEstimates
