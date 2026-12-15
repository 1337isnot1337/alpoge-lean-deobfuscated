/- Reading edition
Shows stage hypotheses pass to subsets, that approximate relations force zero coordinates,
and runs an induction on rank to bound the number of points by C·T^(3ε(w+1)).
-/

import Mathlib
import P.AdditionalResults.C.CoverCardinalityEstimates
import P.AdditionalResults.K.KernelTestStatementAssembly
import P.AdditionalResults.A.AuxiliaryPolynomialSiegelConstruction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.CountingArgument

open Metric Finset

noncomputable section

variable {n : ℕ}

def PairCountingHypotheses (P : UpperHalfPlaneParametrization n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) : Prop :=
  (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ upperHalf, P.β u k₀ = w) ∧ Indep P (LogarithmicSupports S i k i' k') ∧
    v1 ∈ S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧ v2 ∈ S ∧ (v2 = i' ∨ v2 = k')

def BoundedMatrixWitnesses (P : UpperHalfPlaneParametrization n) (S : Finset (Fin n)) (i k i' k' : Fin n) (CellAssignment : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (T : ℝ) : Prop :=
  (CellAssignment : Set ℂ) ⊆ R ∧ (∀ u ∈ CellAssignment, IsPosDetMobiusImage (blockMatrix2 0 (x u)) (P.β u i) (P.β u k)) ∧
    (∀ u ∈ CellAssignment, IsPosDetMobiusImage (blockMatrix2 1 (x u)) (P.β u i') (P.β u k')) ∧
    (i = k → ∀ u ∈ CellAssignment, nonScalar (blockMatrix2 0 (x u))) ∧ (i' = k' → ∀ u ∈ CellAssignment, nonScalar (blockMatrix2 1 (x u))) ∧
    (∀ u ∈ CellAssignment, ∀ j, |(x u j : ℝ)| ≤ T) ∧
    ((∀ s ∈ LogarithmicSupports S i k i' k', P.e s = 0) ∨ ∀ u ∈ CellAssignment, u.im ≤ T)

theorem stageHypotheses_mono {P : UpperHalfPlaneParametrization n} {S : Finset (Fin n)} {i k i' k' : Fin n} {CellAssignment : Finset ℂ}
    {x : ℂ → Fin 8 → ℤ} {T : ℝ} (h : BoundedMatrixWitnesses P S i k i' k' CellAssignment x T) {sSub : Finset ℂ} (hs : sSub ⊆ CellAssignment) :
    BoundedMatrixWitnesses P S i k i' k' sSub x T := by
  obtain ⟨h1, h2, h3, h4, h5, hSubsetCondition, h7⟩ := h
  refine ⟨(Finset.coe_subset.2 hs).trans h1, fun u hu => h2 u (hs hu), fun u hu => h3 u (hs hu),
    fun e u hu => h4 e u (hs hu), fun e u hu => h5 e u (hs hu), fun u hu => hSubsetCondition u (hs hu), ?_⟩
  rcases h7 with h | h
  · exact Or.inl h
  · exact Or.inr fun u hu => h u (hs hu)

theorem exists_polynomial_coefficient_relations {P : UpperHalfPlaneParametrization n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : PairCountingHypotheses P S i k i' k' v1 v2) {CellAssignment : Finset ℂ} {x : ℂ → Fin 8 → ℤ} {T : ℝ}
    (h : BoundedMatrixWitnesses P S i k i' k' CellAssignment x T) (z δ : ℕ) (hz2 : 2 ≤ z) (hzLe2 : z ≤ 8) (hδ : 1 ≤ δ)
    (hst : HasHomogeneousProjectionRelations z δ (CellAssignment : Set ℂ) x) :
    ∃ Q : CardSubsets (z - 1) → (Fin 8 → ℕ) → MvPolynomial (LogarithmicSupports S i k i' k') ℂ,
      (∀ J' : CardSubsets (z - 1), ∃ α ∈ supportedTuples J'.1 (8 * (2 ^ 39 * δ ^ 8)), Q J' α ≠ 0) ∧
      (∀ J' α s, (Q J' α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
      ∀ J' : CardSubsets (z - 1), ∀ u ∈ CellAssignment, ∑ α ∈ supportedTuples J'.1 (8 * (2 ^ 39 * δ ^ 8)),
        MvPolynomial.eval (fun s : LogarithmicSupports S i k i' k' => P.β u s) (Q J' α) * monomialEval4 (x u) α = 0 := by
  obtain ⟨hc, -, hVOneMemS, hv1, hVOneAux, hVTwoAux, hVTwoMemS, hVSpec⟩ := hs
  obtain ⟨hR, hM, hM1, hN, hN1, -, -⟩ := h
  have H := fun J' : CardSubsets (z - 1) => ModularUnlikelyIntersections.H.kernel_test_statement_holds n P S i k i' k' v1 v2 CellAssignment x z δ hc hVOneMemS hv1 hVOneAux
    hVTwoAux hVTwoMemS hVSpec (hR.trans fundStrip_subset_upper) hM hM1 hN hN1 hz2 hzLe2 hδ hst J'.1 J'.2
  choose Q hQLower hQBound hPCubeBound using H
  exact ⟨Q, hQLower, hQBound, hPCubeBound⟩

theorem eq_zero_of_approx_relation (P : UpperHalfPlaneParametrization n) {S₀ : Finset (Fin n)} (d : ℕ)
    (Q : CardSubsets 1 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) (x : ℂ → Fin 8 → ℤ) (u : ℂ)
    (hrel : ∀ J' : CardSubsets 1, ∑ α ∈ supportedTuples J'.1 d,
      MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α) * monomialEval4 (x u) α = 0)
    (U : Set ℂ) (hCover30 : HasApproximateProjectiveChart (evaluatedCoefficientFamily P d Q) (1 / 8) (1 / 8) U) (hu : u ∈ U) : x u = 0 := by
  obtain ⟨t, ch, ht, hd, hb, h0, happ⟩ := hCover30
  funext pivot3
  let a : CardSubsets 1 := ⟨{pivot3}, by simp⟩
  have htu : t u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [ht u hu]
  have hmaps : Set.MapsTo (ch a) (ball 0 1) (closedBall (ch a 0) 3) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ch a q - ch a 0‖ ≤ ‖ch a q‖ + ‖ch a 0‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [h0 a]; linarith [hb a q hq]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd a) hmaps htu
  rw [dist_eq_norm, dist_zero_right] at hs
  have hs' : ‖ch a (t u) - ch a 0‖ ≤ 1 / 2 := by
    have := ht u hu
    linarith
  have hHalfLeNorm : 1 / 2 ≤ ‖ch a (t u)‖ := by
    have := norm_sub_norm_le (ch a 0) (ch a (t u))
    rw [h0 a, norm_sub_rev] at this
    linarith
  obtain ⟨l, hl⟩ := happ u hu a
  have hNonzero : evaluatedCoefficientFamily P d Q a u ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_sub, norm_neg] at hl
    linarith
  obtain ⟨α, hα⟩ : ∃ α, evaluatedCoefficientFamily P d Q a u α ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (funext h)
  have hr := hrel a
  rw [Finset.sum_eq_single_of_mem α.1 α.2
    (fun b hb hNonzero => absurd (singleton_supported_unique pivot3 d b hb α.1 α.2) hNonzero)] at hr
  have hx : monomialEval4 (x u) α.1 = 0 := (mul_eq_zero.1 hr).resolve_left hα
  unfold monomialEval4 at hx
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
  obtain ⟨hxj, hExponentNeZero⟩ := pow_eq_zero_iff'.1 hj
  have hJEq : j = pivot3 := by
    by_contra hne'
    have hAlphaMemFilter := α.2
    simp only [supportedTuples, Finset.mem_filter] at hAlphaMemFilter
    exact hExponentNeZero (hAlphaMemFilter.2 j (by simp [a, hne']))
  subst hJEq
  simpa using hxj

theorem card_le_of_homogeneous_relations {P : UpperHalfPlaneParametrization n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : PairCountingHypotheses P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∀ w : ℕ, w ≤ 6 → ∀ δ : ℕ, 1 ≤ δ → ∃ C : ℝ, ∃ T1 : ℕ, ∀ (T : ℕ) (CellAssignment : Finset ℂ)
      (x : ℂ → Fin 8 → ℤ), T1 ≤ T → BoundedMatrixWitnesses P S i k i' k' CellAssignment x T → HasHomogeneousProjectionRelations (w + 2) δ (CellAssignment : Set ℂ) x →
        (CellAssignment.card : ℝ) ≤ C * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
  classical
  intro w
  induction w with
  | zero =>
    intro _ δ hδ
    obtain ⟨covConst, hMaxNonneg3, hcov⟩ := exists_approximate_chart_cover P (LogarithmicSupports S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    refine ⟨covConst * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2) * 3, 2, ?_⟩
    intro T CellAssignment x hT h hst
    obtain ⟨Q, hQCard2, hQDeg5, hQMemEquations⟩ := exists_polynomial_coefficient_relations hs h 2 δ le_rfl (by norm_num) hδ hst
    have hTwoLeT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    obtain ⟨m, W, hm, hCard18, hW⟩ := hcov (2 - 1) Q hQDeg5 hQCard2 CellAssignment T (1 / 8) (1 / 8) h.1 hTwoLeT2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2.2.2
    have hB : ∀ j, ((CellAssignment.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
      intro j
      rcases hW j with hc | hc
      · have hempty : CellAssignment.filter (fun u => u ∈ W j) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro u hu hUMem
          have h0 := eq_zero_of_approx_relation P _ Q x u (fun J' => hQMemEquations J' u hu) _ hc ⟨hUMem, hu⟩
          have hUCondition := (h.2.1 u hu).1
          rw [h0] at hUCondition
          simp [blockMatrix2, Matrix.det_fin_two] at hUCondition
        rw [hempty]
        norm_num
      · exact hc
    have hcard := card_le_of_cover CellAssignment m W hCard18 3 hB
    have hOneLeT : (1 : ℝ) ≤ T := by linarith
    have hLogSq2 : Real.log (T / (1 / 8)) ^ 2 ≤ 16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε) := by
      have hDivEighthEq : (T : ℝ) / (1 / 8) = 8 * T := by ring
      have h4 : Real.log ((T : ℝ) ^ 4) = 4 * Real.log T := by
        rw [Real.log_pow]; norm_num
      have hLogRatioLe : Real.log (T / (1 / 8)) ≤ 4 * Real.log T := by
        rw [← h4, hDivEighthEq]
        apply Real.log_le_log (by positivity)
        have hEightLeTCube : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTwoLeT2 3
          norm_num at this
          linarith
        have hTFourthEq : (T : ℝ) ^ 4 = T * T ^ 3 := by ring
        nlinarith
      have h0 : 0 ≤ Real.log (T / (1 / 8)) := Real.log_nonneg (by rw [hDivEighthEq]; linarith)
      have := log_sq_le_rpow3 T (3 * ε) hOneLeT (by positivity)
      nlinarith
    calc (CellAssignment.card : ℝ) ≤ m * 3 := hcard
      _ ≤ (covConst * (1 / 8 : ℝ)⁻¹ ^ 2 * Real.log (T / (1 / 8)) ^ 2) * 3 :=
          mul_le_mul_of_nonneg_right hm (by norm_num)
      _ ≤ (covConst * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε))) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hLogSq2 (mul_nonneg hMaxNonneg3 (by positivity))
      _ = _ := by rw [Nat.cast_zero, zero_add, mul_one]; ring
  | succ w ih =>
    intro hw δ hδ
    have hOneLeScaledDeltaPow : 1 ≤ 8 * (2 ^ 39 * δ ^ 8) := by
      have : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
      have : 1 ≤ 2 ^ 39 := Nat.one_le_two_pow
      nlinarith
    obtain ⟨rho, hRhoPos, boxThreshold, box_estimate⟩ := ModularUnlikelyIntersections.H.generic_point_models (8 * (2 ^ 39 * δ ^ 8))
      (Finset.Nat.antidiagonalTuple 8 (8 * (2 ^ 39 * δ ^ 8))).card ε hOneLeScaledDeltaPow hε
    have hD1 : 1 ≤ degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε := by
      have hh : 1 ≤ inverseEpsCeil ε := by
        unfold inverseEpsCeil
        exact Nat.one_le_iff_ne_zero.2 (by
          have : 0 < 16 / ε := by positivity
          exact (Nat.ceil_pos.2 this).ne')
      have hp : 1 ≤ (8 * (2 ^ 39 * δ ^ 8)) ^ 8 := Nat.one_le_pow _ _ hOneLeScaledDeltaPow
      have h2 : 2 ≤ 2 ^ 26 * (8 * (2 ^ 39 * δ ^ 8)) ^ 8 * inverseEpsCeil ε := by
        have : 2 ≤ 2 ^ 26 := by norm_num
        calc 2 ≤ 2 ^ 26 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
      unfold degreeBound20 auxDegree3
      omega
    obtain ⟨C', invThreshold, hInductiveBound⟩ := ih (by omega) (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε) hD1
    obtain ⟨covConst, hMaxNonneg3, hcov⟩ := exists_approximate_chart_cover P (LogarithmicSupports S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    have hMinRhoPos : 0 < min rho (1 / 2) := lt_min hRhoPos (by norm_num)
    refine ⟨covConst * (4 / (min rho (1 / 2)) ^ 2) *
      ((2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|),
      max (max boxThreshold invThreshold) 2, ?_⟩
    intro T CellAssignment x hT h hst
    have hBoxThresholdLeT : boxThreshold ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hIndThresholdLeT : invThreshold ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have hTwoLeT2 : 2 ≤ T := le_trans (le_max_right _ _) hT
    have hTwoLeT : (2 : ℝ) ≤ T := by exact_mod_cast hTwoLeT2
    have hTPos : (0 : ℝ) < T := by linarith
    obtain ⟨Q, hQCard2, hQDeg5, hQMemEquations⟩ := exists_polynomial_coefficient_relations hs h (w + 1 + 2) δ (by omega) (by omega) hδ hst
    have hNegEpsPowPos := Real.rpow_pos_of_pos hTPos (-ε)
    have hNegPowLeOne2 : (T : ℝ) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hr0 : 0 < min rho (1 / 2) * (T : ℝ) ^ (-ε) / 2 := by positivity
    have hScaledRadiusLeQuarter : min rho (1 / 2) * (T : ℝ) ^ (-ε) / 2 ≤ 1 / 4 := by
      have := min_le_right rho (1 / 2 : ℝ)
      nlinarith
    have hNegPowPos : 0 < (T : ℝ) ^ (-(2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) :=
      Real.rpow_pos_of_pos hTPos _
    have hNegPowLeQuarter : (T : ℝ) ^ (-(2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ 1 / 4 := by
      have h1 : (T : ℝ) ^ (-(2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ (T : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) := Nat.cast_nonneg _
          linarith)
      have h2 : (T : ℝ) ^ (-(2 : ℝ)) = 1 / (T : ℝ) ^ 2 := by
        rw [Real.rpow_neg hTPos.le, Real.rpow_two, one_div]
      have h3 : 1 / (T : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ 1 / 4 := h3
    obtain ⟨m, W, hm, hCard18, hW⟩ := hcov (w + 1 + 2 - 1) Q hQDeg5 hQCard2 CellAssignment T
      (min rho (1 / 2) * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
      h.1 hTwoLeT hr0 hScaledRadiusLeQuarter hNegPowPos hNegPowLeQuarter h.2.2.2.2.2.2
    have hA1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hB : ∀ j, ((CellAssignment.filter (fun u => u ∈ W j)).card : ℝ) ≤
        (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      intro j
      rcases hW j with hc | hc
      · have hUs : ((CellAssignment.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) ⊆ W j ∩ CellAssignment := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact ⟨hu'.2, hu'.1⟩
        have hc' := ModularUnlikelyIntersections.A.relationIndex_mono _ _ (evaluatedCoefficientFamily P (8 * (2 ^ 39 * δ ^ 8)) Q)
          (min rho (1 / 2) * (T : ℝ) ^ (-ε) / 2) (rho * (T : ℝ) ^ (-ε) / 2)
          ((T : ℝ) ^ (-(2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
          ((T : ℝ) ^ (-(2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) _ _
          (by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) hNegEpsPowPos.le)
          le_rfl hUs hc
        obtain ⟨t, ch, hChartSpec⟩ := (approxRelation_iff _ _ _ _).1 hc'
        have hrel : vanishingRelations (w + 1 + 2) (8 * (2 ^ 39 * δ ^ 8)) (evaluatedCoefficientFamily P (8 * (2 ^ 39 * δ ^ 8)) Q) x
            ((CellAssignment.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) := by
          intro J' u hu
          have hu' : u ∈ CellAssignment := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
          exact (Finset.sum_coe_sort (supportedTuples J'.1 (8 * (2 ^ 39 * δ ^ 8)))
            (fun α => MvPolynomial.eval (fun s : LogarithmicSupports S i k i' k' => P.β u s) (Q J' α) *
              monomialEval4 (x u) α)).trans (hQMemEquations J' u hu')
        have hxb : ∀ u ∈ ((CellAssignment.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ), ∀ j',
            |(x u j' : ℝ)| ≤ (T : ℝ) :=
          fun u hu j' => h.2.2.2.2.2.1 u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 j'
        have hBoxEstimate := box_estimate (w + 1 + 2) x T _ (evaluatedCoefficientFamily P (8 * (2 ^ 39 * δ ^ 8)) Q) t ch (by omega)
          (by omega) (fun J' => card_supportedIndex_le J'.1 _) hBoxThresholdLeT hxb hrel hChartSpec
        have hFilterEstimate := hInductiveBound T (CellAssignment.filter (fun u => u ∈ W j)) x hIndThresholdLeT
          (stageHypotheses_mono h (Finset.filter_subset _ _)) hBoxEstimate
        calc _ ≤ C' * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := hFilterEstimate
          _ ≤ |C'| * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith
      · calc _ ≤ 3 := hc
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith [abs_nonneg C']
    have hcard := card_le_of_cover CellAssignment m W hCard18 _ hB
    have hte := Real.rpow_pos_of_pos hTPos ε
    have hInvRadiusSqEq : (min rho (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 =
        4 / (min rho (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε) := by
      have ht : (T : ℝ) ^ (-ε) = ((T : ℝ) ^ ε)⁻¹ := Real.rpow_neg hTPos.le ε
      have hTwoEpsPowEqSq : (T : ℝ) ^ (2 * ε) = ((T : ℝ) ^ ε) ^ 2 := by
        rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul hTPos.le, Real.rpow_two]
      rw [ht, hTwoEpsPowEqSq]
      have h1 : min rho (1 / 2) ≠ 0 := hMinRhoPos.ne'
      have h2 : (T : ℝ) ^ ε ≠ 0 := hte.ne'
      field_simp
      ring
    have hLogSq2 : Real.log (T / (T : ℝ) ^ (-(2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) =
        (2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) * Real.log T := by
      rw [Real.log_div hTPos.ne' hNegPowPos.ne', Real.log_rpow hTPos]
      ring
    have hls := log_sq_le_rpow3 T ε (by linarith) hε
    have hPowProductEq : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) =
        (T : ℝ) ^ (3 * ε * (((w + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add hTPos, ← Real.rpow_add hTPos]
      congr 1
      push_cast
      ring
    have hScaledPowNonneg : 0 ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      have := abs_nonneg C'
      positivity
    calc (CellAssignment.card : ℝ) ≤ m * ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := hcard
      _ ≤ (covConst * (min rho (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 *
            Real.log (T / (T : ℝ) ^ (-(2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hm hScaledPowNonneg
      _ = covConst * (4 / (min rho (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * Real.log T ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          rw [hInvRadiusSqEq, hLogSq2]; ring
      _ ≤ covConst * (4 / (min rho (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * ((2 / ε) ^ 2 * (T : ℝ) ^ ε)) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ hScaledPowNonneg
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hMaxNonneg3 (by positivity))
          exact mul_le_mul_of_nonneg_left hls (by positivity)
      _ = (covConst * (4 / (min rho (1 / 2)) ^ 2) *
            ((2 * (degreeBound20 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|)) *
            ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by ring
      _ = _ := by rw [hPowProductEq]

end

end ModularUnlikelyIntersections.H.CountingArgument
