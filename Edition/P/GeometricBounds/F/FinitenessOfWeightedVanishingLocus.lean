/- Reading edition
Proves finiteness of zeros away from polynomial roots under local analytic and growth
hypotheses using a continuous weighted quotient that decays at infinity.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Filter Topology Metric Set Polynomial

namespace ArithmeticCore.MilnorWood2.Order

private def weightedZeroQuotient (Q : ℂ[X]) (N : ℂ → ℝ) (m : ℕ) (T : Finset ℂ) (t : ℂ) : ℝ :=
  N t ^ 2 * ‖Q.eval t‖ ^ (m + 1) / ∏ β ∈ T, ‖t - β‖

private lemma weightedZeroQuotient_le {Q : ℂ[X]} {N : ℂ → ℝ} {m k : ℕ} {C : ℝ} (T : Finset ℂ)
    (hGrowthBound12 : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k) (t : ℂ) :
    weightedZeroQuotient Q N m T t ≤ ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖ := by
  unfold weightedZeroQuotient
  have hP : 0 ≤ ∏ β ∈ T, ‖t - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  by_cases hEvalNe54 : Q.eval t = 0
  · simp [hEvalNe54]
  · refine div_le_div_of_nonneg_right ?_ hP
    calc N t ^ 2 * ‖Q.eval t‖ ^ (m + 1) = ‖Q.eval t‖ * (‖Q.eval t‖ ^ m * N t ^ 2) := by ring
      _ ≤ ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left (hGrowthBound12 t hEvalNe54) (norm_nonneg _)

private lemma polynomial_ratio_tendsto_zero (Q : ℂ[X]) (C : ℝ) (k : ℕ) (T : Finset ℂ)
    (hT : Q.natDegree + 2 * k < T.card) :
    Tendsto (fun t => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖) (cocompact ℂ) (𝓝 0) := by
  set d := Q.natDegree
  set a := ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖
  set R := 1 + 2 * ∑ β ∈ T, ‖β‖
  set K := a * |C| * 2 ^ k * 2 ^ T.card
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := by
    have : 0 ≤ ∑ β ∈ T, ‖β‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hEventuallyLarge : ∀ᶠ t in cocompact ℂ, R ≤ ‖t‖ := tendsto_norm_cocompact_atTop.eventually_ge_atTop R
  refine squeeze_zero_norm' (a := fun t => K / ‖t‖) ?_ (tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop)
  filter_upwards [hEventuallyLarge] with t ht
  have h1 : 1 ≤ ‖t‖ := hR.trans ht
  have hNormPos : 0 < ‖t‖ := zero_lt_one.trans_le h1
  have hQ : ‖Q.eval t‖ ≤ a * ‖t‖ ^ d := by
    rw [eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range (d + 1), Q.coeff i * t ^ i‖
        ≤ ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i * t ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖ * ‖t‖ ^ i := by simp [norm_pow]
      _ ≤ ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖ * ‖t‖ ^ d :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
      _ = a * ‖t‖ ^ d := by rw [Finset.sum_mul]
  have hk : (1 + ‖t‖ ^ 2) ^ k ≤ 2 ^ k * ‖t‖ ^ (2 * k) := by
    have : 1 + ‖t‖ ^ 2 ≤ 2 * ‖t‖ ^ 2 := by nlinarith
    calc (1 + ‖t‖ ^ 2) ^ k ≤ (2 * ‖t‖ ^ 2) ^ k := pow_le_pow_left₀ (by positivity) this k
      _ = 2 ^ k * ‖t‖ ^ (2 * k) := by rw [mul_pow, pow_mul]
  have hP : (‖t‖ / 2) ^ T.card ≤ ∏ β ∈ T, ‖t - β‖ := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β hβ => ?_
    have hBetaLe : 2 * ‖β‖ ≤ R - 1 := by
      have := Finset.single_le_sum (f := fun β : ℂ => ‖β‖) (fun _ _ => norm_nonneg _) hβ
      simp only [R]
      linarith
    have := norm_sub_norm_le t β
    linarith
  have hPowPos : 0 < (‖t‖ / 2) ^ T.card := by positivity
  have hProdNonneg34 : 0 ≤ ∏ β ∈ T, ‖t - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hnorm : ‖‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖‖
      = ‖Q.eval t‖ * (|C| * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖ := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_norm, abs_of_nonneg hProdNonneg34,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖t‖ ^ 2) ^ k)]
  rw [hnorm]
  calc ‖Q.eval t‖ * (|C| * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖
      ≤ (a * ‖t‖ ^ d) * (|C| * (2 ^ k * ‖t‖ ^ (2 * k))) / (‖t‖ / 2) ^ T.card :=
        div_le_div₀ (by positivity)
          (mul_le_mul hQ (mul_le_mul_of_nonneg_left hk (abs_nonneg C)) (by positivity) (by positivity))
          hPowPos hP
    _ ≤ K / ‖t‖ := by
        rw [div_le_div_iff₀ hPowPos hNormPos]
        calc a * ‖t‖ ^ d * (|C| * (2 ^ k * ‖t‖ ^ (2 * k))) * ‖t‖
            = (a * |C| * 2 ^ k) * ‖t‖ ^ (d + 2 * k + 1) := by ring
          _ ≤ (a * |C| * 2 ^ k) * ‖t‖ ^ T.card :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hT) (by positivity)
          _ = K * (‖t‖ / 2) ^ T.card := by
            rw [div_pow]
            field_simp
            ring

private lemma continuous_weightedZeroQuotient {Q : ℂ[X]} {N : ℂ → ℝ} {m k : ℕ} {C : ℝ} {T : Finset ℂ}
    (hcont : ContinuousOn N {t | Q.eval t ≠ 0}) (hNonneg70 : ∀ t, Q.eval t ≠ 0 → 0 ≤ N t)
    (hGrowthBound12 : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k)
    (hT : ∀ β ∈ T, Q.eval β ≠ 0 ∧ ∃ M, ∀ᶠ w in 𝓝 β, N w ≤ M * ‖w - β‖) :
    Continuous (weightedZeroQuotient Q N m T) := by
  classical
  have hEvalCont : Continuous fun t => Q.eval t := Q.continuous
  have hProdNonneg34 : ∀ S : Finset ℂ, Continuous fun t : ℂ => ∏ β ∈ S, ‖t - β‖ := fun S =>
    continuous_finsetProd _ fun β _ => (continuous_id.sub continuous_const).norm
  have hF0 : ∀ t, 0 ≤ weightedZeroQuotient Q N m T t := fun t => by
    unfold weightedZeroQuotient
    exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  by_cases hEvalZero84 : Q.eval t₀ = 0
  ·
    have ht₀ : t₀ ∉ T := fun h => (hT t₀ h).1 hEvalZero84
    have hP : ∏ β ∈ T, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => ht₀ (h ▸ hβ))
    have hQuotientZero : weightedZeroQuotient Q N m T t₀ = 0 := by simp [weightedZeroQuotient, hEvalZero84]
    have hB : Tendsto (fun t => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖) (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous fun t : ℂ => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) := by fun_prop
      have := hc.continuousAt.div (hProdNonneg34 T).continuousAt hP
      simpa [Pi.div_def, hEvalZero84] using this.tendsto
    rw [ContinuousAt, hQuotientZero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB hF0
      (weightedZeroQuotient_le T hGrowthBound12)
  by_cases hT₀ : t₀ ∈ T
  ·
    obtain ⟨-, M, hM⟩ := hT t₀ hT₀
    have hQuotientZero : weightedZeroQuotient Q N m T t₀ = 0 := by
      simp [weightedZeroQuotient, Finset.prod_eq_zero (f := fun β => ‖t₀ - β‖) hT₀ (by simp)]
    have hP : ∏ β ∈ T.erase t₀, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hβ) h.symm)
    have hD : Tendsto (fun w => M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T.erase t₀, ‖w - β‖)
        (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous fun w : ℂ => M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) := by fun_prop
      have := hc.continuousAt.div (hProdNonneg34 _).continuousAt hP
      simpa [Pi.div_def] using this.tendsto
    have hEvalNeNear : ∀ᶠ w in 𝓝 t₀, Q.eval w ≠ 0 := hEvalCont.continuousAt.eventually_ne hEvalZero84
    have hle : ∀ᶠ w in 𝓝 t₀, weightedZeroQuotient Q N m T w ≤
        M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T.erase t₀, ‖w - β‖ := by
      filter_upwards [hM, hEvalNeNear] with w hw hw'
      have hN := hNonneg70 w hw'
      have hsq : N w ^ 2 ≤ (M * ‖w - t₀‖) ^ 2 := pow_le_pow_left₀ hN hw 2
      unfold weightedZeroQuotient
      rw [← Finset.mul_prod_erase T (fun β => ‖w - β‖) hT₀]
      rcases eq_or_ne w t₀ with rfl | hw₀
      · simp
      have ha : 0 < ‖w - t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw₀)
      have hP' : 0 ≤ ∏ β ∈ T.erase t₀, ‖w - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      rw [← div_div]
      refine div_le_div_of_nonneg_right ?_ hP'
      rw [div_le_iff₀ ha]
      have hq : 0 ≤ ‖Q.eval w‖ ^ (m + 1) := pow_nonneg (norm_nonneg _) _
      nlinarith [mul_le_mul_of_nonneg_right hsq hq]
    rw [ContinuousAt, hQuotientZero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall hF0) hle
  ·
    have hP : ∏ β ∈ T, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hT₀ (h ▸ hβ))
    have hN : ContinuousAt N t₀ :=
      hcont.continuousAt ((isOpen_ne_fun hEvalCont continuous_const).mem_nhds hEvalZero84)
    exact ((hN.pow 2).mul (hEvalCont.continuousAt.norm.pow (m + 1))).div (hProdNonneg34 T).continuousAt hP

theorem vanishing_locus_fiber_bound : VanishingLocusFiberBound := by
  intro Q N m k C _ hcont hlocal ⟨t₁, hT1Mem3, hT1Not⟩
  by_contra hinf
  obtain ⟨T, hTSub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Q.natDegree + 2 * k + 1)
  have hTProp : ∀ β ∈ T, Q.eval β ≠ 0 ∧ N β = 0 := fun β hβ => hTSub (Finset.mem_coe.2 hβ)
  have hNonneg70 : ∀ t, Q.eval t ≠ 0 → 0 ≤ N t := fun t ht => by
    obtain ⟨h, -, hh, -⟩ := (hlocal t ht).2.1
    exact hh ▸ norm_nonneg _
  have hT : ∀ β ∈ T, Q.eval β ≠ 0 ∧ ∃ M, ∀ᶠ w in 𝓝 β, N w ≤ M * ‖w - β‖ := fun β hβ =>
    ⟨(hTProp β hβ).1, (hlocal β (hTProp β hβ).1).2.2 (hTProp β hβ).2⟩
  have hGrowthBound12 : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k :=
    fun t ht => (hlocal t ht).1
  set F := weightedZeroQuotient Q N m T with hF
  have hFc : Continuous F := continuous_weightedZeroQuotient hcont hNonneg70 hGrowthBound12 hT
  have hF0 : ∀ t, 0 ≤ F t := fun t => by
    simp only [hF, weightedZeroQuotient]
    positivity
  have hPosImp : ∀ t, 0 < F t → Q.eval t ≠ 0 ∧ t ∉ T := by
    intro t ht
    refine ⟨fun h0 => ?_, fun htT => ?_⟩
    · simp [hF, weightedZeroQuotient, h0] at ht
    · simp [hF, weightedZeroQuotient, (hTProp t htT).2] at ht
  have hProdPos2 : ∀ t ∉ T, 0 < ∏ β ∈ T, ‖t - β‖ := fun t ht =>
    Finset.prod_pos fun β hβ => norm_pos_iff.2 (sub_ne_zero.2 fun h => ht (h ▸ hβ))
  have hFPos : 0 < F t₁ := by
    have htNotMem : t₁ ∉ T := fun h => hT1Not (hTProp t₁ h).2
    simp only [hF, weightedZeroQuotient]
    exact div_pos (mul_pos (pow_pos (lt_of_le_of_ne (hNonneg70 t₁ hT1Mem3) (Ne.symm hT1Not)) 2)
      (pow_pos (norm_pos_iff.2 hT1Mem3) _)) (hProdPos2 t₁ htNotMem)
  have hFTendsto : Tendsto F (cocompact ℂ) (𝓝 0) :=
    squeeze_zero hF0 (weightedZeroQuotient_le T hGrowthBound12)
      (polynomial_ratio_tendsto_zero Q C k T (by omega))
  obtain ⟨s, hs⟩ := hFc.exists_forall_ge' t₁
    ((hFTendsto.eventually (gt_mem_nhds hFPos)).mono fun _ h => h.le)
  have hFs : 0 < F s := hFPos.trans_le (hs t₁)
  set P : ℂ[X] := ∏ β ∈ T, (X - Polynomial.C β) with hP
  have hNormEval : ∀ w, ‖P.eval w‖ = ∏ β ∈ T, ‖w - β‖ := fun w => by
    simp [hP, eval_prod, norm_prod]
  have hopen : IsOpen {t | F t = F s} := by
    refine isOpen_iff_mem_nhds.2 fun t (ht : F t = F s) => ?_
    obtain ⟨hEvalNe54, htT⟩ := hPosImp t (ht ▸ hFs)
    have hPEvalNe : P.eval t ≠ 0 := norm_ne_zero_iff.1 ((hNormEval t).symm ▸ (hProdPos2 t htT).ne')
    obtain ⟨h, han, hh, hle⟩ := (hlocal t hEvalNe54).2.1
    set G : ℂ → ℂ := fun w => h w ^ 2 * Q.eval w ^ (m + 1) / P.eval w with hG
    have hNormG2 : ∀ w, ‖G w‖ = ‖h w‖ ^ 2 * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T, ‖w - β‖ := fun w => by
      simp only [hG, norm_div, norm_mul, norm_pow, hNormEval]
    have hd : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ G w := by
      filter_upwards [han.eventually_analyticAt, P.continuous.continuousAt.eventually_ne hPEvalNe]
        with w hw hGeneratedAux
      exact ((hw.differentiableAt.pow 2).mul (Q.differentiableAt.pow _)).div P.differentiableAt hGeneratedAux
    have hNormGEq : ‖G t‖ = F s := by
      rw [hNormG2, hh, ← ht]
      rfl
    have hGLeF : ∀ᶠ w in 𝓝 t, ‖G w‖ ≤ F w := by
      filter_upwards [hle] with w hw
      rw [hNormG2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hmax : IsLocalMax (norm ∘ G) t := by
      filter_upwards [hGLeF] with w hw
      exact hw.trans ((hs w).trans hNormGEq.ge)
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hmax, hGLeF] with w hw hWlEq
    exact le_antisymm (hs w) (by rw [← hNormGEq, ← hw]; exact hWlEq)
  have huniv : {t | F t = F s} = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hFc continuous_const, hopen⟩ ⟨s, rfl⟩
  obtain ⟨β, hβ⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  have hFEq6 : F β = F s := by
    have : β ∈ {t | F t = F s} := huniv ▸ mem_univ β
    exact this
  have hFZero : F β = 0 := by
    simp [hF, weightedZeroQuotient, (hTProp β hβ).2]
  exact hFs.ne' (hFEq6 ▸ hFZero)

end ArithmeticCore.MilnorWood2.Order
