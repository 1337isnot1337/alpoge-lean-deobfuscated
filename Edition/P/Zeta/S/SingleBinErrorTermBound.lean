/- Reading edition
Proves a per-bin error bound under positivity, support, and lower-sum hypotheses on the
profile family, producing the scaled bin-wise estimate whose sum over bins is bounded in
the assembly step.
-/

module

public import P.Zeta.B.BinScaleAndProfileSumBounds
public import P.Zeta.W.WindowedBlockProfileBounds
public import P.Zeta.S.StepApproximationTargetError

@[expose] public section

namespace ZetaTheory.TargetApprox

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

set_option maxHeartbeats 800000 in
theorem singleBin_error_term_bound {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 C1 δ γ : ℝ} {ψ : G → ℂ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hη : 0 < η) (hEtaLeBeta : η ≤ β) (hBetaLe7 : β ≤ 1 / 16) (hFourBetaLe : 4 * β ≤ Δ)
    (hDeltaLe13 : Δ ≤ 1 / 4) (hε : 0 < ε) (hEightEps : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hu0 : 1 ≤ 2 * ε * T) (hTLowerTen : 4 * Real.log (1 / ε + 1) ≤ T)
    (hPhiRange : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (hPhiZero5 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (hPhiLarge : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ + Δ ≤ T) (τ : G)
    (hFloorEq : ∀ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊) :
    (∀ s : ℕ, 0 ≤ binCoeff φ η β ε T Δ γ ψ τ r * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) ∧
      ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, binCoeff φ η β ε T Δ γ ψ τ r * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) ≤ 1 ∧
      ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, binCoeff φ η β ε T Δ γ ψ τ r * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
          ((binScale ε T Δ r : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
              (C1 * Real.log (binScale ε T Δ r) + δ * T) +
            dampedMass T (stepAtom η φ τ (binScale ε T Δ r) s) *
              mass2 T (stepAtom η φ τ (binScale ε T Δ r) s) / Fintype.card G) ≤
        approxScaleConst ε T Δ c1 ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
          ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
            ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
          (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by
  classical
  have hBetaPos : 0 < β := lt_of_lt_of_le hη hEtaLeBeta
  have hΔ : 0 < Δ := by linarith
  have hTPos : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  have hRDeltaLeT : (r : ℝ) * Δ ≤ T := by linarith
  obtain ⟨hn1, hn2, hExpLeN, hNineLeN, hLogLt, hLogAux, hComp, hNAux⟩ :=
    binScale_and_profileSum_bounds (φ := φ) (c1 := c1) hη hEtaLeBeta hBetaLe7 hε hEightEps hc1 hΔ hu0 hTLowerTen hPhiRange hPhiLarge hRDeltaLeT τ
  have hTermsNonneg : ∀ k, 0 ≤ binProfile φ ε T Δ τ r k := fun k => (hPhiRange _ _ _ _).1
  have hTermsZeroPastBeta : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → binProfile φ ε T Δ τ r k = 0 :=
    fun k hk => hPhiZero5 _ _ _ _ hk
  obtain ⟨hInitialEstimate, hBoundAux, hNormAux, hEstimateAux3, hEstimateAux, hIntegralBound3, hWeightedBound, hFinalEstimate⟩ :=
    windowedBlock_bounds_and_variation (a := (r : ℝ) * Δ) hη hEtaLeBeta hFourBetaLe (by linarith) hr0 hTermsNonneg hTermsZeroPastBeta
  obtain ⟨htm, hTauEstimate, -, -⟩ := target_measurable_bounds_support_integral hψ (γ := γ) (u0 := 2 * ε * T) (by linarith) hTPos.le τ
  have hExpHalfDeltaLe : Real.exp (Δ / 2) ≤ 73 / 64 := by
    have h1 : |Δ / 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := le_abs_self (Real.exp (Δ / 2) - 1 - Δ / 2)
    nlinarith
  set n : ℝ := (binScale ε T Δ r : ℝ) with hn
  set weightedTerms := profileSum η β (binProfile φ ε T Δ τ r) with hCountDef2
  set N := approxScaleConst ε T Δ c1 with hNEq4
  set b := 2 * ε * T / (2 * ε * T + r * Δ) with hbDef
  set I := ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, dampedBlockSum η β ((r : ℝ) * Δ) Δ
    (binProfile φ ε T Δ τ r) u with hI3
  set W := ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u with hCast2
  have hBPos : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hbDef, div_le_one (by positivity)]; linarith
  have hnPos : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hExpLeN
  have hOneLeN : 1 ≤ n := le_trans (Real.one_le_exp (by positivity)) hExpLeN
  have hNPos : 0 < N := by rw [hNEq4]; unfold approxScaleConst; positivity
  have hIPos : 0 < I := lt_of_lt_of_le (by positivity) hIntegralBound3
  have hWNonneg : 0 ≤ W := intervalIntegral.integral_nonneg (by nlinarith) (fun u _ => (hTauEstimate u).1)
  have hW : W ≤ 2 * b * Δ := by
    have hI : IntervalIntegrable (target γ ψ (2 * ε * T) T τ) MeasureTheory.volume
        ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) := by
      refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun htm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun u => ?_
      show ‖target γ ψ (2 * ε * T) T τ u‖ ≤ ‖(2 : ℝ)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hTauEstimate u).1]
      have h1 := (hTauEstimate u).2
      have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      norm_num; linarith
    calc W ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * b := by
          refine intervalIntegral.integral_mono_on (by nlinarith) hI intervalIntegrable_const ?_
          intro u hu
          refine (hTauEstimate u).2.trans ?_
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ b :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith
      _ = 2 * b * Δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcc : binCoeff φ η β ε T Δ γ ψ τ r = W / I := rfl
  set cc := binCoeff φ η β ε T Δ γ ψ τ r with hCcDef
  have hCcNonneg : 0 ≤ cc := by rw [hcc]; exact div_nonneg hWNonneg hIPos.le
  have hCcCountLe : cc * weightedTerms ≤ 16 * b := by
    have h1 : weightedTerms * Δ ≤ 8 * I := by linarith [hIntegralBound3]
    have h2 : cc * (weightedTerms * Δ) ≤ cc * (8 * I) := mul_le_mul_of_nonneg_left h1 hCcNonneg
    have h3 : cc * (8 * I) = 8 * W := by rw [hcc]; field_simp
    have h4 : cc * weightedTerms * Δ ≤ 16 * b * Δ := by linarith [h2, h3, hW]
    exact le_of_mul_le_mul_right h4 hΔ
  have hCcNCOneLe : cc * n * c1 ≤ 16 * b * η := by
    have h1 : cc * (c1 * n) ≤ cc * (η * weightedTerms) := mul_le_mul_of_nonneg_left hComp hCcNonneg
    have h2 : cc * (η * weightedTerms) = η * (cc * weightedTerms) := by ring
    have h3 : η * (cc * weightedTerms) ≤ η * (16 * b) := mul_le_mul_of_nonneg_left hCcCountLe hη.le
    linarith
  have hw0 : ∀ s : ℕ, 0 ≤ cc * N * Real.exp ((s : ℝ) * η / 2) := fun s =>
    mul_nonneg (mul_nonneg hCcNonneg hNPos.le) (Real.exp_pos _).le
  have hsS : ∀ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, (r : ℝ) * Δ ≤ (s : ℝ) * η := by
    intro s hs
    unfold blockIndices at hs
    exact (Finset.mem_filter.1 hs).2.1
  have hExpProductEq : N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) =
      c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε) * Real.exp (Δ / 2) /
        (40 * b * η) := by
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add, hNEq4]
    unfold approxScaleConst
    field_simp
  have hScaledExpSumLeOne : ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) ≤ 1 := by
    rw [← Finset.mul_sum]
    calc cc * N * ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2)
        ≤ cc * N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) :=
          mul_le_mul_of_nonneg_left hFinalEstimate (mul_nonneg hCcNonneg hNPos.le)
      _ = cc * (c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε)) *
            Real.exp (Δ / 2) / (40 * b * η) := by rw [mul_assoc cc N, hExpProductEq]; ring
      _ ≤ cc * (c1 * n) * Real.exp (Δ / 2) / (40 * b * η) := by
          gcongr
      _ ≤ 16 * b * η * Real.exp (Δ / 2) / (40 * b * η) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [hCcNCOneLe]) (Real.exp_pos _).le
      _ = 2 / 5 * Real.exp (Δ / 2) := by field_simp; ring
      _ ≤ 1 := by linarith
  refine ⟨hw0, hScaledExpSumLeOne, ?_⟩
  have hLogTwoDivEpsPos : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hLogErrorNonneg : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 := by
    have h1 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      mul_nonneg (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ δ * T := mul_nonneg hδ hTPos.le
    linarith
  set X := |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 with hLiftEq
  have hLogNNonneg : 0 ≤ Real.log n := Real.log_nonneg hOneLeN
  have hEachExpTermBound : ∀ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ,
      n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          dampedMass T (stepAtom η φ τ (binScale ε T Δ r) s) *
            mass2 T (stepAtom η φ τ (binScale ε T Δ r) s) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) * X := by
    intro s hs
    obtain ⟨hcs, hSBounds, hci, hSExtra⟩ := shiftedStep_support_and_integrals hη hr0 hTermsNonneg hTermsZeroPastBeta hs (T := T) (by linarith)
    have hShiftedFunctionEq : ∀ τ' u, stepAtom η φ τ (binScale ε T Δ r) s τ' u =
        if τ = τ' then shiftedStepFunction η (binProfile φ ε T Δ τ r) s u else 0 := by
      intro τ' u
      unfold stepAtom
      by_cases h : τ = τ'
      · subst h
        rw [if_pos rfl, if_pos rfl, hFloorEq s hs]
        rfl
      · rw [if_neg h, if_neg h]
    have hShiftedFunctionalEq : dampedMass T (stepAtom η φ τ (binScale ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, shiftedStepFunction η (binProfile φ ε T Δ τ r) s u * Real.exp (-u) := by
      unfold dampedMass
      simp_rw [hShiftedFunctionEq]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    have hShiftedValueEq : mass2 T (stepAtom η φ τ (binScale ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, shiftedStepFunction η (binProfile φ ε T Δ τ r) s u := by
      unfold mass2
      simp_rw [hShiftedFunctionEq]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    rw [hShiftedFunctionalEq, hShiftedValueEq]
    have hIntegralNonneg2 : 0 ≤ ∫ u in (0 : ℝ)..T, shiftedStepFunction η (binProfile φ ε T Δ τ r) s u :=
      intervalIntegral.integral_nonneg hTPos.le (fun u _ => hSBounds u)
    have hIntegralNonneg : 0 ≤ ∫ u in (0 : ℝ)..T, shiftedStepFunction η (binProfile φ ε T Δ τ r) s u * Real.exp (-u) :=
      intervalIntegral.integral_nonneg hTPos.le (fun u _ => mul_nonneg (hSBounds u) (Real.exp_pos _).le)
    have hEtaProductNonneg : 0 ≤ η * weightedTerms := by positivity
    have hExpNegSEtaPos : 0 < Real.exp (-((s : ℝ) * η)) := Real.exp_pos _
    have hdiag : (∫ u in (0 : ℝ)..T, shiftedStepFunction η (binProfile φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, shiftedStepFunction η (binProfile φ ε T Δ τ r) s u) ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) := by
      calc _ ≤ (Real.exp (-((s : ℝ) * η)) * (η * weightedTerms)) * (η * weightedTerms) :=
            mul_le_mul hSExtra hci hIntegralNonneg2 (by positivity)
        _ = Real.exp (-((s : ℝ) * η)) * (η * weightedTerms) ^ 2 := by ring
        _ ≤ Real.exp (-((s : ℝ) * η)) * n ^ 2 := by
            gcongr
        _ = _ := by ring
    have hOneLeCardG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hWeightedIntegralProduct : (∫ u in (0 : ℝ)..T, shiftedStepFunction η (binProfile φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, shiftedStepFunction η (binProfile φ ε T Δ τ r) s u) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) :=
      (div_le_self (mul_nonneg hIntegralNonneg hIntegralNonneg2) hOneLeCardG).trans hdiag
    have hCLogNBound : C1 * Real.log n ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C1) hLogNNonneg).trans
        (mul_le_mul_of_nonneg_left hLogLt (abs_nonneg _))
    have hne2 : 0 ≤ n ^ 2 * Real.exp (-((s : ℝ) * η)) := by positivity
    have := mul_le_mul_of_nonneg_left (show C1 * Real.log n + δ * T ≤
      |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T by linarith) hne2
    have hScaledXEq : n ^ 2 * Real.exp (-((s : ℝ) * η)) * X = n ^ 2 * Real.exp (-((s : ℝ) * η)) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T) +
          n ^ 2 * Real.exp (-((s : ℝ) * η)) := by rw [hLiftEq]; ring
    linarith [this, hWeightedIntegralProduct, hScaledXEq]
  have hCardMulExpBound : ((blockIndices η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
      ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun s hs =>
      Real.exp_le_exp.2 (by linarith [hsS s hs])
  have hcard : ((blockIndices η β ((r : ℝ) * Δ) Δ).card : ℝ) ≤ Δ / η * Real.exp (Δ / 2) := by
    have h1 := hCardMulExpBound.trans hFinalEstimate
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add] at h1
    have h2 : 0 < Real.exp ((r : ℝ) * Δ / 2) := Real.exp_pos _
    have h3 : ((blockIndices η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
        (Δ / η * Real.exp (Δ / 2)) * Real.exp ((r : ℝ) * Δ / 2) := by linarith
    exact le_of_mul_le_mul_right h3 h2
  have hExpSumLe : ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) ≤
      Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    calc _ ≤ (blockIndices η β ((r : ℝ) * Δ) Δ).card • Real.exp (-((r : ℝ) * Δ / 2)) :=
          Finset.sum_le_card_nsmul _ _ _ fun s hs => Real.exp_le_exp.2 (by linarith [hsS s hs])
      _ = ((blockIndices η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp (-((r : ℝ) * Δ / 2)) :=
          nsmul_eq_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have hBNExpBound : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
      Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)) := by
    have h1 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
        b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
          Real.exp (-((r : ℝ) * Δ / 2)) := by gcongr
    have h2 : Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
        Real.exp (-((r : ℝ) * Δ / 2)) = Real.exp (ε * T) * b ^ 2 / ε *
          (Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) +
            b * Real.exp (-((r : ℝ) * Δ / 2)) := by ring
    rw [h3, h2, mul_one] at h1
    have h4 : b * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Real.exp (-((r : ℝ) * Δ / 2)) := by
      have := Real.exp_pos (-((r : ℝ) * Δ / 2))
      nlinarith
    linarith
  have hScaledSumEq : N * Δ / c1 * (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) =
      N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) := by
    rw [Real.exp_neg (ε * T), hNEq4]
    unfold approxScaleConst
    field_simp
  have hCcNLe : cc * n ≤ 16 * b * η / c1 := by rw [le_div_iff₀ hc1]; linarith [hCcNCOneLe]
  have hNExpProductNonneg : 0 ≤ N * n * X * (Δ / η) * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    positivity
  have hCcExpProductBound : cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) ≤
      N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
    calc cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)))
        = (cc * n) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := by ring
      _ ≤ (16 * b * η / c1) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := mul_le_mul_of_nonneg_right hCcNLe hNExpProductNonneg
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) * (b * n * Real.exp (-((r : ℝ) * Δ / 2))) := by
          field_simp
      _ ≤ 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) := by
          gcongr
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1 *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)))) := by ring
      _ = 16 * Real.exp (Δ / 2) * X * (N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2)))) := by rw [hScaledSumEq]
      _ = (640 * Real.exp (Δ / 2)) * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by ring
      _ ≤ 730 * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
          gcongr
          linarith
      _ = _ := by ring
  calc ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
        (n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          dampedMass T (stepAtom η φ τ (binScale ε T Δ r) s) *
            mass2 T (stepAtom η φ τ (binScale ε T Δ r) s) / Fintype.card G)
      ≤ ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
          (n ^ 2 * Real.exp (-((s : ℝ) * η)) * X) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hEachExpTermBound s hs) (hw0 s)
    _ = cc * N * (n ^ 2 * X) * ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η)) =
            Real.exp (-((s : ℝ) * η / 2)) := by rw [← Real.exp_add]; ring_nf
        calc _ = cc * N * (n ^ 2 * X) * (Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η))) := by
              ring
          _ = _ := by rw [h]
    _ ≤ cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) :=
        mul_le_mul_of_nonneg_left hExpSumLe (by positivity)
    _ ≤ _ := hCcExpProductBound

end ZetaTheory.TargetApprox
