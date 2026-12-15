/- Reading edition
Proves numeric bounds on error terms at scales G and T and uses them for a filtering
estimate for dominated moduli families with truncation radius between ϖG² and G⁴.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.T.TruncatedDominatedFilter
public import P.Zeta.R.RationalPerturbationPathEstimates
public import P.Zeta.F.FilterParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.TruncatedFilterArithmetic

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem modulus_bound_mono {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (h : isModuliDominated K Q) :
    isModuliDominated K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  have : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by positivity
  exact mul_le_mul_of_nonneg_left hK this

private theorem pow_add_log_error_le_two_mul_pow {G m σ : ℝ} (hG : 10 ^ 4 ≤ G) (hMG : m ≤ G) (hσ : 1 ≤ σ)
    (hSigmaLe4 : σ ≤ 3 * G ^ 3) :
    G ^ 10 + 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) + 2 * (1 / (8 * (2 * G ^ 10)))
      ≤ 2 * G ^ 10 := by
  have hGPos8 : 0 < G := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ G := by linarith
  have hLeGTenth : 0 < G ^ 10 := by positivity
  have hx : σ / (1 / (2 * G ^ 10)) = σ * (2 * G ^ 10) := by field_simp
  have hx0 : 0 < σ * (2 * G ^ 10) := by positivity
  have hSigmaLe : σ * (2 * G ^ 10) ≤ G ^ 14 := by
    have h1 : σ * (2 * G ^ 10) ≤ 3 * G ^ 3 * (2 * G ^ 10) := mul_le_mul_of_nonneg_right hSigmaLe4 (by positivity)
    have h2 : 3 * G ^ 3 * (2 * G ^ 10) = 6 * G ^ 13 := by ring
    have h3 : 6 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : G * G ^ 13 = G ^ 14 := by ring
    linarith
  have hLogBound28 : Real.log (σ / (1 / (2 * G ^ 10))) ≤ 14 * G := by
    rw [hx]
    calc Real.log (σ * (2 * G ^ 10)) ≤ Real.log (G ^ 14) := Real.log_le_log hx0 hSigmaLe
      _ = 14 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 14 * G := by linarith [Real.log_le_sub_one_of_pos hGPos8]
  have hLogNonneg : 0 ≤ Real.log (σ / (1 / (2 * G ^ 10))) := by
    rw [hx]; apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hσ (by have := one_le_pow₀ (n := 10) hOneLeG5; linarith)
  have hA : 20 * (5 * m) * σ ≤ 300 * G ^ 4 := by
    have : m * σ ≤ G * (3 * G ^ 3) := mul_le_mul hMG hSigmaLe4 (by linarith) hGPos8.le
    nlinarith
  have hB : 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) ≤ 300 * G ^ 4 * (15 * G) := by
    apply mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have hGFifth : (10 : ℝ) ^ 20 ≤ G ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hG 5
    norm_num at this ⊢; linarith
  have hC : 300 * G ^ 4 * (15 * G) ≤ G ^ 10 / 2 := by
    have e1 : 300 * G ^ 4 * (15 * G) = 4500 * G ^ 5 := by ring
    have e2 : G ^ 10 = G ^ 5 * G ^ 5 := by ring
    rw [e1, e2]; nlinarith
  have hD : 2 * (1 / (8 * (2 * G ^ 10))) ≤ G ^ 10 / 2 := by
    have : 2 * (1 / (8 * (2 * G ^ 10))) ≤ 1 := by
      rw [div_eq_mul_inv]; have : (8 * (2 * G ^ 10))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  linarith

private theorem pow_add_mul_log_le_pow {G : ℝ} (hG : 10 ^ 4 ≤ G) :
    G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8) ≤ G ^ 64 := by
  have hGPos8 : 0 < G := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ G := by linarith
  have h2 : 2 * G ^ 10 ≤ G ^ 11 := by
    have : 2 * G ^ 10 ≤ G * G ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : G * G ^ 10 = G ^ 11 := by ring
    linarith
  have hLogBound28 : Real.log ((2 * G ^ 10) ^ 8) ≤ 88 * G := by
    rw [Real.log_pow]
    have : Real.log (2 * G ^ 10) ≤ Real.log (G ^ 11) := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    have hl := Real.log_le_sub_one_of_pos hGPos8
    push_cast at this ⊢
    nlinarith
  have hp : (2 * G ^ 10) ^ 6 = 64 * G ^ 60 := by ring
  have hp0 : 0 ≤ (2 * G ^ 10) ^ 6 := by positivity
  have hGCubeLower2 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  calc G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8)
      ≤ G ^ 10 + 64 * G ^ 60 * (88 * G) := by rw [hp] at hp0 ⊢; nlinarith
    _ ≤ G ^ 64 := by
      have e1 : G ^ 64 = G ^ 61 * G ^ 3 := by ring
      have e2 : G ^ 10 ≤ G ^ 61 := pow_le_pow_right₀ hOneLeG5 (by norm_num)
      have hGPowNonneg : 0 ≤ G ^ 61 := by positivity
      have hProdEq : 64 * G ^ 60 * (88 * G) = 5632 * G ^ 61 := by ring
      rw [e1, hProdEq]; nlinarith

private theorem sum_inv_errors_le_neg_rpow {T G m : ℝ} (hT : 10 ^ 8 ≤ T) (hTLeG : T ≤ G) (hmLeT : m ≤ T) :
    100 / T + 5 * m * (1 / (2 * G ^ 10)) + 3 * (1 / (8 * (2 * G ^ 10))) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ G := by linarith
  have hLeGTenth : T ^ 3 ≤ G ^ 10 := by
    have h1 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hTPos4.le hTLeG 3
    have h2 : G ^ 3 ≤ G ^ 10 := pow_le_pow_right₀ hOneLeG5 (by norm_num)
    linarith
  have hFiveTSqLe : 5 * T ^ 2 ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hmTLeTSq : m * T ≤ T ^ 2 := by
    have e : T ^ 2 = T * T := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hmLeT hTPos4.le
  have a1 : 5 * m * (1 / (2 * G ^ 10)) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hTPos4]
    nlinarith
  have a2 : 3 * (1 / (8 * (2 * G ^ 10))) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hTPos4]
    nlinarith
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg hTPos4.le, ← Real.sqrt_eq_rpow]
  set t := Real.sqrt T with htDef2
  have htSq : t * t = T := Real.mul_self_sqrt hTPos4.le
  have htPos : 0 < t := Real.sqrt_pos.mpr hTPos4
  have ht : 102 ≤ t := by nlinarith
  have h3 : 100 / T + 1 / T + 1 / T ≤ t⁻¹ := by
    have e : 100 / T + 1 / T + 1 / T = 102 / T := by ring
    rw [e, ← htSq, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem exists_truncated_moduli_filter : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R' : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R' →
      (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (K : ∀ i, w.VanishingWeights sc (Q i) a) (B : SampleDomain → ResidueBox (κ := κ) Q), Uniform2 B →
      w.PathApproximation ((windowFamily (κ := κ) ϖ R' K).Y B) (sc.G ^ 64) (sc.G ^ 64) (PrimePowerApproximation.lowDigitSum sc 4) := by
  obtain ⟨c₀, hc₀⟩ := ZetaTheory.Filter.UniformProfileFilter.exists_truncated_dominated_filter
  refine ⟨c₀ + 13000, ?_⟩
  intro w sc g hScaleBound Θ hΘ hThetaLeT κ m hm hmLeTheta hKappaLe ϖ R' hTLeVarpi hVarpiBound hRLower hRLeGFourth Q _ hQ hLogTheta a K B hB
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hThetaPowLeT2 : Θ ^ c₀ ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaLeT
  have hTLarge : (10 : ℝ) ^ 8 ≤ sc.T := by
    have h1 : Θ ^ 4 ≤ Θ ^ (c₀ + 13000) := pow_le_pow_right₀ hOneLeTheta (by omega)
    have h2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    norm_num at h2 ⊢; linarith
  have hGLarge : (10 : ℝ) ^ 4 ≤ sc.G := by linarith
  have hGPos8 : 0 < sc.G := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ sc.G := by linarith
  have hThetaBound5 : Θ ≤ sc.T := by
    have : Θ ≤ Θ ^ (c₀ + 13000) := le_self_pow₀ hOneLeTheta (by omega)
    linarith
  have hCompanion2 : ScaleBounds7 c₀ sc g := hScaleBound.mono (by omega)
  have hQBound : isModuliDominated ((g.β * sc.T) ^ c₀) Q :=
    modulus_bound_mono (pow_le_pow_right₀ hScaleBound.one_le_beta_mul_T (by omega)) hQ
  obtain ⟨hA, -⟩ := hc₀ w sc g hCompanion2 Θ hΘ hThetaPowLeT2 κ m hm hmLeTheta hKappaLe ϖ R' hTLeVarpi hVarpiBound hRLower hRLeGFourth Q hQBound hLogTheta a K B hB
  set G := sc.G with hGEq2
  set S₁ : ℝ := 2 * G ^ 10 with hS₁
  set σ : ℝ := 1 + (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) with hSigmaDef
  have hTRootNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos4.le _
  have hTRootLe : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    simpa using this
  have hσ1 : 1 ≤ σ := by have : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) := by positivity
                         linarith
  have hSigmaLe4 : σ ≤ 3 * G ^ 3 := by
    have hk : (κ : ℝ) ≤ sc.T := hKappaLe.trans hThetaBound5
    have hm1 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T * (2 * sc.T) * sc.T := by
      apply mul_le_mul (mul_le_mul hk hm1 (by positivity) hTPos4.le) hTRootLe hTRootNonneg (by positivity)
    have h2 : sc.T * (2 * sc.T) * sc.T ≤ 2 * G ^ 3 := by
      have : sc.T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hTPos4.le hTLeG 3
      nlinarith
    have h3 : (1 : ℝ) ≤ G ^ 3 := one_le_pow₀ hOneLeG5
    linarith
  have hcard : Real.log (Fintype.card (ResidueBox (κ := κ) Q)) ≤ σ ^ 2 := by
    have h1 : (Fintype.card (ResidueBox (κ := κ) Q) : ℝ) = ∏ α : CoordIndex2 κ m, (Q α.2 : ℝ) := by
      simp [ResidueBox, Fintype.card_pi, ZMod.card]
    rw [h1, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    have h2 : ∑ α : CoordIndex2 κ m, Real.log (Q α.2) ≤ ∑ _α : CoordIndex2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
      Finset.sum_le_sum fun α _ => (hLogTheta α.2).trans (by linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith
  have hS0 : 0 < S₁ := by positivity
  have hGLeGCube : G ≤ G ^ 3 := le_self_pow₀ hOneLeG5 (by norm_num)
  have hGCubeLower2 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hGLarge 3
    norm_num at this ⊢; linarith
  have hFourGCubeLe : 4 * G ^ 3 ≤ G ^ 10 := by
    have e : G ^ 10 = G ^ 7 * G ^ 3 := by ring
    have h7 : G ≤ G ^ 7 := le_self_pow₀ hOneLeG5 (by norm_num)
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hS1Lower : 8 * G ^ 3 ≤ S₁ := by rw [hS₁]; linarith
  have hr : TransferCertificate.ModulusTransfer.ScaleConditions2 (S₁ ^ 8) S₁ (1 / S₁) := by
    refine ⟨?_, le_rfl, ?_, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · have h1 : S₁ ^ 8 ≤ G ^ 81 := by
        have e : G ^ 81 = G * (G ^ 10) ^ 8 := by ring
        have e2 : S₁ ^ 8 = 2 ^ 8 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
        rw [e, e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (S₁ ^ 8) ^ 140 ≤ (G ^ 81) ^ 140 := pow_le_pow_left₀ (by positivity) h1 140
      have h3 : (G ^ 81) ^ 140 ≤ G ^ (c₀ + 13000) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeG5 (by omega)
      exact h2.trans (h3.trans hScaleBound.lambdaLe)
  have hθ : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ S₁ := by
    push_cast
    have : (m : ℝ) ≤ G := hmLeTheta.trans (hThetaBound5.trans hTLeG)
    linarith
  have hMG : (m : ℝ) ≤ G := hmLeTheta.trans (hThetaBound5.trans hTLeG)
  have hR := pow_add_log_error_le_two_mul_pow hGLarge hMG hσ1 hSigmaLe4
  have key := TransferCertificate.ModulusTransfer.approx_cut_out_in_weight hr (η := 1 / (8 * S₁)) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) hB
    ((combineNodes ϖ R' fun v => placeModFamily (κ := κ) K v).fix B hB) (5 * (m : ℝ≥0)) hθ hσ1 (by linarith) hcard hA
    (by push_cast; linarith)
    (by have : G ^ 10 ≤ S₁ ^ 8 / 4 := by
          have e : S₁ ^ 8 / 4 = 64 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
          rw [e]; nlinarith [one_le_pow₀ (n := 10) hOneLeG5, one_le_pow₀ (n := 7) (one_le_pow₀ (n := 10) hOneLeG5),
            (by ring : (G ^ 10) ^ 8 = G ^ 10 * (G ^ 10) ^ 7)]
        exact this)
  refine Setup2.PathApproximation.mono w key ?_ ?_ ?_
  · push_cast
    have : S₁ ≤ G ^ 64 := by
      have e : G ^ 64 = G ^ 54 * G ^ 10 := by ring
      have hGLePow2 : G ≤ G ^ 54 := le_self_pow₀ hOneLeG5 (by norm_num)
      rw [hS₁, e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · exact pow_add_mul_log_le_pow hGLarge
  · push_cast
    exact sum_inv_errors_le_neg_rpow hTLarge hTLeG (hmLeTheta.trans hThetaBound5)

end ZetaTheory.Filter.TruncatedFilterArithmetic
