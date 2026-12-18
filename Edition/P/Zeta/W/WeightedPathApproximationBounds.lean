/- Reading edition
Establishes scaling and weighted-combination bounds for path approximations of limit data and vanishing-weight families. It also proves a quadratic triple-combination estimate for integer-step points. The parameter inequalities assume A at least 100, A ^ 40 at most T, T at most G, and bounds on N and K. Warning: `threshold_le_half` states T at most G, with no half. Warning: `hCancel8` binds two different hundredfold bounds.
-/

module
public import P.Zeta.P.ProfileControlledApproxEstimate
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.Zeta.S.SaturatedFamilyApproximation
public import P.Zeta.D.DyadicFiberDegreeBound
public import P.ZeroEstimates.L.LinearFormJetHeightBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedPathApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem pathApproximation_smul2 {w : ZeroEstimates.Setup2} {x : w.A.M.F} {R D e : ℝ} (h : w.PathApproximation x R D e) (c : ℝ≥0) :
    w.PathApproximation (c • x) (c * R) (c * D) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, IsRat.smul w.additionLawsExistIff hy c, ?_⟩
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hd c.2

theorem pathApproximation_weighted_sum {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] (x : σ → w.A.M.F) (c : σ → ℝ≥0)
    (K : ℝ≥0) (hK : 1 ≤ K) (hc : ∀ i, c i ≤ K) (ω : PrimeWeights2) {G e₀ : ℝ} (hG : 1 ≤ G) (he₀ : 0 < e₀)
    (hKMulLe : (K : ℝ) * e₀ ≤ 1) (hx0 : ∀ i, (x i).mean2 = 0) (hx : ∀ i, w.PathApproximation (x i) G G e₀)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀))) / 1 ^ 3 ≤ ω.Λ) :
    w.PathApproximation (coneSum Finset.univ fun i => c i • x i)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  have hK0 : (0 : ℝ≥0) < K := lt_of_lt_of_le one_pos hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcx : (fun i => c i • x i) = fun i => (c i / K) • (K • x i) := by
    funext i
    rw [smul_smul, div_mul_cancel₀ _ hK0.ne']
  rw [hcx]
  refine (ZeroEstimates.Setup2.weighted_box_sum_path_approx w Finset.univ (N := Fintype.card σ + 1) (by simp) (by omega)
    (fun i => K • x i) (fun i => c i / K) ω (R₀ := K * G) (B₀ := K * G) (e₀ := K * e₀) (e₁ := 1)
    (fun i _ => by rw [Filtration2.degree_smul, hx0 i, mul_zero])
    (fun i _ => pathApproximation_smul2 (hx i) K)
    (fun i _ => by rw [div_le_one hK0]; exact hc i)
    (by nlinarith) (by positivity) (by positivity) hKMulLe one_pos rfl hΛ).1

theorem pathApproximation_vanishing_sum {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) a) (c : σ → ℝ≥0) (K : ℝ≥0) (hK : 1 ≤ K)
    (hc : ∀ i, c i ≤ K) {e₀ : ℝ} (he₀ : 0 < e₀) (hee : sc.e ≤ e₀) (hKMulLe : (K : ℝ) * e₀ ≤ 1)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀))) / 1 ^ 3 ≤ sc.ω.Λ) :
    TransferCertificate.HasUniformPathApproximation (StructuralData.stack fun α => StructuralData.smul (c α) (J α).toRationalApproximantFamily.toStructuralData)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  intro X hX
  have hUniformCoord : ∀ α, Uniform2 (fun o => X o α) := ZeroEstimates.nondegenerate_component3 (X := fun α o => X o α) hX
  have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  exact pathApproximation_weighted_sum (fun α => (J α).Y fun o => X o α) c K hK hc sc.ω hG he₀ hKMulLe
    (fun α => (J α).mean _ (hUniformCoord α)) (fun α => Setup2.PathApproximation.mono w ((J α).approx _ (hUniformCoord α)) le_rfl le_rfl hee) hΛ

open AuxiliaryTheory.LocalModels in
theorem exists_triple_quad_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ZeroEstimates.Setup2) (vectors : Fin 3 → w.A.M.F) (R₀ : ℕ)
    (hz : ∀ v, LocalModels.IsIntegerStep (vectors v) R₀), (∀ v, w.A.isFiniteBasic (vectors v)) → 1 ≤ R₀ →
    w.d.D ((TransferCertificate.chartData three_injective vectors R₀ hz).supportFiltration.eval2 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
      ∑ v, w.d.D (vectors v) + C * (R₀ : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := ZetaTheory.Probabilistic.NodeDegreeBounds.degree_fiber_bound
  refine ⟨45 * max C 0, by positivity, fun w vectors R₀ hz hfin hR => ?_⟩
  let E : ArithmeticModel.IntegralSupportData w.A 3 := ZeroEstimates.integerExpansionData (fun v => TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v))
    (fun v => TransferCertificate.det_chart_matrix _) (TransferCertificate.pairwise_chart_det_ne_zero three_injective) vectors R₀ hz hfin
    (Finset.univ.sup fun v => matrixHeight (TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v)))
    (fun v => Finset.le_sup (f := fun v => matrixHeight (TransferCertificate.chartMatrix ((![0, 1, 2] : Fin 3 → ℤ) v)))
      (Finset.mem_univ v))
  have hoff : E.IsAdapted ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [expansion_eval_eq_homogeneous E.toData2 (fun v => E.cast v)]
    simp [evalFirstRow, E, ZeroEstimates.integerExpansionData, TransferCertificate.chartMatrix]
  have key := hC w.A w.d 3 E ![0, 1, 2] 2 R₀ (by norm_num) three_injective (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) hR
  have hE : TransferCertificate.chartData three_injective vectors R₀ hz = E.toData2 := rfl
  simp only [Int.cast_one, Int.cast_zero]
  rw [hE, LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hoff]
  have hn : ∀ v, norm2 (E.z v) ≤ R₀ := fun v =>
    GenericFiberSampling.norm_le_of_bounded2 w.A.mass (by positivity) (ZeroEstimates.bounded_of_integerStep2 (hz v))
  have hS2 : ∑ v, norm2 (E.z v) ^ 2 ≤ 3 * (R₀ : ℝ) ^ 2 := by
    calc ∑ v, norm2 (E.z v) ^ 2 ≤ ∑ _v : Fin 3, (R₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (MetricCone.normOf_nonneg _) (hn v) 2
      _ = 3 * (R₀ : ℝ) ^ 2 := by simp
  have hS0 : 0 ≤ ∑ v, norm2 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => by positivity
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR
  have hLogFourLeThree : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((2 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢
    linarith
  have hLogFourNonneg : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have hLogSixRZeroLe : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 6 * R₀ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((3 : ℕ) : ℝ) * R₀ by positivity)
    norm_num at this ⊢
    linarith
  have hLogSixRZeroNonneg : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; nlinarith)
  have hMaxCNonneg : 0 ≤ max C 0 := le_max_right _ _
  have t1 : C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm2 (E.z v) ^ 2 ≤
      max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
    calc C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm2 (E.z v) ^ 2
        ≤ max C 0 * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm2 (E.z v) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
          push_cast
          gcongr
          have := hLogFourLeThree
          norm_num at this ⊢
          linarith
  have t2 : C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤
      max C 0 * 3 * R₀ * (6 * R₀) := by
    calc C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀)
        ≤ max C 0 * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * R₀ * (6 * R₀) := by
          push_cast
          gcongr
          simpa using hLogSixRZeroLe
  have hsum : ∑ v, w.d.D (E.z v) = ∑ v, w.d.D (vectors v) := rfl
  have hKeySum := key
  rw [hsum] at hKeySum
  change w.d.D (E.eval2 (1, 0)) ≤ _
  nlinarith [hKeySum, t1, t2]

theorem parameter_bounds_of_pow_le {A T G N K : ℝ} (hA : 100 ≤ A) (hAPowFortyLeT : A ^ 40 ≤ T) (hTLeG : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * A ^ 2) (hK1 : 1 ≤ K) (hK : K ≤ A) :
    K * (T ^ 2)⁻¹ ≤ 1 ∧ N * (K * G + 2) ≤ G ^ 2 / 100 ∧
      N * (K * G) + 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        G ^ 8 ∧
      8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹))) / 1 ^ 3 ≤ G ^ 14 ∧
      100 * A * N * (K * (T ^ 2)⁻¹) ≤ 1 / T ∧
      0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hAPowLeT : ∀ k : ℕ, k ≤ 40 → A ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hA1 hk).trans hAPowFortyLeT
  have hASixLeT := hAPowLeT 6 (by norm_num)
  have hAFiveLeT := hAPowLeT 5 (by norm_num)
  have hACubeLeT := hAPowLeT 3 (by norm_num)
  have hA2 : A ^ 2 ≥ 10000 := by nlinarith
  have hHundredLeT : 100 ≤ T := le_trans (by nlinarith [hAPowLeT 1 (by norm_num)]) (hAPowLeT 1 (by norm_num))
  have hTPos : 0 < T := by linarith
  have hHundredLeG : 100 ≤ G := by linarith
  have hGPos : 0 < G := by linarith
  have hKG : K ≤ G := by nlinarith [hAPowLeT 1 (by norm_num)]
  have hNLeACube : N ≤ A ^ 3 := by nlinarith
  have hNLeG : N ≤ G := by linarith
  have hNPos : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have hS : N * (K * G + 2) ≤ G ^ 2 / 100 := by
    have h1 : K * G + 2 ≤ 2 * A * G := by nlinarith
    have h2 : N * (K * G + 2) ≤ 3 * A ^ 2 * (2 * A * G) :=
      mul_le_mul hN h1 (by positivity) (by positivity)
    have hACubePos : 0 < A ^ 3 := pow_pos (by linarith) 3
    have h3 : 600 * A ^ 3 ≤ A ^ 5 := by
      have : A ^ 5 = A ^ 2 * A ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) hACubePos.le
    have h4 : A ^ 5 ≤ G := hAFiveLeT.trans hTLeG
    have h5 : 600 * A ^ 3 * G ≤ G * G := mul_le_mul_of_nonneg_right (h3.trans h4) hGPos.le
    have hProductEq : 3 * A ^ 2 * (2 * A * G) = 6 * A ^ 3 * G := by ring
    rw [hProductEq] at h2
    have h7 : G ^ 2 / 100 = G * G / 100 := by ring
    rw [h7, le_div_iff₀ (by norm_num)]
    nlinarith
  have hS0 : 0 < N * (K * G + 2) := by positivity
  have hLogRatioLeGPow : Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 4 := by
    have hx : 0 < 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) := by positivity
    refine (Real.log_le_sub_one_of_pos hx).trans ?_
    have he : 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) = 2 * (N * (K * G + 2)) * T ^ 2 / K := by
      field_simp
    rw [he, sub_le_iff_le_add, div_le_iff₀ hK0]
    have hTSqLeGSq : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hTPos.le hTLeG 2
    have : 2 * (N * (K * G + 2)) * T ^ 2 ≤ 2 * (G ^ 2 / 100) * G ^ 2 := by gcongr
    nlinarith [pow_pos hGPos 4]
  have hLogRatioNonneg : 0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : K * (T ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    have hKGNonneg : 0 ≤ K * G := by positivity
    have h2 : 1 * (K * G + 2) ≤ N * (K * G + 2) := mul_le_mul_of_nonneg_right hN1 (by linarith)
    linarith
  have hH : N * (K * G) + 2000 * N * (N * (K * G + 2)) *
      Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 8 := by
    have h1 : N * (K * G) ≤ G ^ 3 := by
      calc N * (K * G) ≤ G * (G * G) := by gcongr
        _ = G ^ 3 := by ring
    have h2 : 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        2000 * G * (G ^ 2 / 100) * G ^ 4 := by gcongr
    have h3 : G ^ 3 + 2000 * G * (G ^ 2 / 100) * G ^ 4 ≤ G ^ 8 := by
      have e1 : 2000 * G * (G ^ 2 / 100) * G ^ 4 = 20 * G ^ 7 := by ring
      have e2 : G ^ 8 = G * G ^ 7 := by ring
      have hGCubeLeGSeven : G ^ 3 ≤ G ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hCancel8 : 100 * G ^ 7 ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right hHundredLeG (by positivity)
      have hGSevenNonneg : 0 ≤ G ^ 7 := by positivity
      rw [e1, e2]
      linarith
    linarith
  refine ⟨?_, hS, hH, ?_, ?_, hLogRatioNonneg⟩
  · rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have hNCubeLeGCube : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hNPos.le hNLeG 3
    have hTotalNonneg : 0 ≤ N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by positivity
    rw [one_pow, div_one]
    calc 8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
          Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)))
        ≤ 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 := by gcongr
      _ ≤ G ^ 14 := by
          have e1 : 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 = 8 / 100 * G ^ 13 := by ring
          have e2 : G ^ 14 = G * G ^ 13 := by ring
          have hCancel8 : 100 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right hHundredLeG (by positivity)
          have : 0 ≤ G ^ 13 := by positivity
          rw [e1, e2]
          linarith
  · have h1 : 100 * A * N * K ≤ 300 * A ^ 4 := by
      have : 100 * A * N * K ≤ 100 * A * (3 * A ^ 2) * A := by gcongr
      have e : 100 * A * (3 * A ^ 2) * A = 300 * A ^ 4 := by ring
      linarith
    have h2 : 300 * A ^ 4 ≤ T := by
      have e : A ^ 6 = A ^ 2 * A ^ 4 := by ring
      have h : 300 * A ^ 4 ≤ A ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 100 * A * N * (K * (T ^ 2)⁻¹) = (100 * A * N * K) * (T ^ 2)⁻¹ := by ring
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 / T := by
          rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hTPos.ne', one_mul, one_div]

end ZetaTheory.WeightedPathApproximation
