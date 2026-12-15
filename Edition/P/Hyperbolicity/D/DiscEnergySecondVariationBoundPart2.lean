/- Reading edition
Uses a second order quotient expansion with uniform cubic remainder and circle averaging
to bound the energy of exponentially rescaled analytic disc perturbations.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.C.CubicRemaindersForNormsAndQuotients
import P.Hyperbolicity.C.ComplexVectorSquaredNormEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2

open SquaredNormEstimates

variable {N : ℕ}

private def energyLinearCoeff (x v p q : ComplexVec N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (q - γ • x)) / (normSq2 x : ℂ) - 2 * (normSq2 p : ℂ) * (star x ⬝ᵥ v) / (normSq2 x : ℂ) ^ 2

private def energyQuadraticCoeff (x v w p q u : ComplexVec N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (u - γ • v)) / (normSq2 x : ℂ) - 2 * (star p ⬝ᵥ (q - γ • x)) * (star x ⬝ᵥ v) / (normSq2 x : ℂ) ^ 2 +
    2 * (normSq2 p : ℂ) * (star x ⬝ᵥ v) ^ 2 / (normSq2 x : ℂ) ^ 3 - 2 * (normSq2 p : ℂ) * (star x ⬝ᵥ w) / (normSq2 x : ℂ) ^ 2

private def energyMixedCoeff (x v p q : ComplexVec N) (γ : ℂ) : ℝ :=
  (normSq2 (q - γ • x - (star x ⬝ᵥ v / (normSq2 x : ℂ)) • p) - projectiveMetricSq x v * normSq2 p) / normSq2 x

private lemma quotient_second_order_regroup2 (t α β μ ν : ℂ) (P Q V D : ℝ) (hD : 0 < D) :
    P / D + (2 * (t * α).re / D - P * (2 * (t * β).re) / D ^ 2) +
      ((‖t‖ ^ 2 * Q + 2 * (t ^ 2 * μ).re) / D - 2 * (t * α).re * (2 * (t * β).re) / D ^ 2 +
        P * ((2 * (t * β).re) ^ 2 / D ^ 3 - (‖t‖ ^ 2 * V + 2 * (t ^ 2 * ν).re) / D ^ 2)) =
    P / D + (t * (2 * α / (D : ℂ) - 2 * (P : ℂ) * β / (D : ℂ) ^ 2)).re +
      (t ^ 2 * (2 * μ / (D : ℂ) - 2 * α * β / (D : ℂ) ^ 2 + 2 * (P : ℂ) * β ^ 2 / (D : ℂ) ^ 3 -
        2 * (P : ℂ) * ν / (D : ℂ) ^ 2)).re +
      ‖t‖ ^ 2 * ((Q + ‖β / (D : ℂ)‖ ^ 2 * P - 2 * (β / (D : ℂ) * star α).re - (D * V - ‖β‖ ^ 2) / D ^ 2 * P) / D) := by
  have hD' : D ≠ 0 := hD.ne'
  have hNormSqT : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hNormSqBeta : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hNormSqDiv : ‖β / (D : ℂ)‖ ^ 2 = (β.re * β.re + β.im * β.im) / D ^ 2 := by
    rw [norm_div, div_pow, hNormSqBeta, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hNormSqT, hNormSqBeta, hNormSqDiv, show t ^ 2 = t * t by ring, show β ^ 2 = β * β by ring, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

private lemma exists_uniform_cubic_remainder_bound (N : ℕ) (M m : ℝ) (hm : 0 < m) : ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧
    ∀ (x v w r p q u k : ComplexVec N) (γ t : ℂ), ‖x‖ ≤ M → ‖v‖ ≤ M → ‖w‖ ≤ M → ‖r‖ ≤ M → m ≤ normSq2 x → ‖t‖ ≤ s₀ →
      normSq2 (p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r)) /
              normSq2 (x + t • v + t ^ 2 • w + t ^ 3 • r) ≤
        normSq2 p / normSq2 x + (t * energyLinearCoeff x v p q γ).re + (t ^ 2 * energyQuadraticCoeff x v w p q u γ).re +
          ‖t‖ ^ 2 * energyMixedCoeff x v p q γ + K * ‖t‖ ^ 3 * (normSq2 p + normSq2 q + normSq2 u + normSq2 k + ‖γ‖ ^ 2) := by
  obtain ⟨A, hADef⟩ : ∃ A : ℝ, A = N * M ^ 2 := ⟨_, rfl⟩
  have hANonneg : 0 ≤ A := by rw [hADef]; positivity
  obtain ⟨K', τ₀, hK', hTau, hRemainder⟩ :=
    QuadraticExpansionRemainders.exists_quotient_cubic_remainder_bound (K := 8 * (4 + 10 * A) + 32 * A + 1) hm (by positivity)
  refine ⟨K', min τ₀ 1, hK', lt_min hTau one_pos, ?_⟩
  intro x v w r p q u k γ t hx hv hw hr hGammaBound ht
  have htLeOne : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have htLeTau : ‖t‖ ≤ τ₀ := ht.trans (min_le_left _ _)
  have hNormT : 0 ≤ ‖t‖ := norm_nonneg t
  have hnx : normSq2 x ≤ A := hADef ▸ sq_norm_le_dim_mul_bound_sq hx
  have hNormV : normSq2 v ≤ A := hADef ▸ sq_norm_le_dim_mul_bound_sq hv
  have hNormW : normSq2 w ≤ A := hADef ▸ sq_norm_le_dim_mul_bound_sq hw
  have hnr : normSq2 r ≤ A := hADef ▸ sq_norm_le_dim_mul_bound_sq hr
  have hnum : p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r) =
      p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum]
  set G := ‖γ‖ ^ 2 with hG
  set S := normSq2 p + normSq2 q + normSq2 u + normSq2 k + G with hS
  have hGNonneg : 0 ≤ G := sq_nonneg _
  have hp0 := sum_norm_sq_nonneg21 p
  have hq0 := sum_norm_sq_nonneg21 q
  have hu0 := sum_norm_sq_nonneg21 u
  have hk0 := sum_norm_sq_nonneg21 k
  have hS0 : 0 ≤ S := by positivity
  have hGALe : G * A ≤ A * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hANonneg
  have hγx : normSq2 (γ • x) ≤ G * A := by rw [sum_norm_sq_smul5]; exact mul_le_mul_of_nonneg_left hnx hGNonneg
  have hGammaV : normSq2 (γ • v) ≤ G * A := by rw [sum_norm_sq_smul5]; exact mul_le_mul_of_nonneg_left hNormV hGNonneg
  have hGammaW : normSq2 (γ • w) ≤ G * A := by rw [sum_norm_sq_smul5]; exact mul_le_mul_of_nonneg_left hNormW hGNonneg
  have hGammaR : normSq2 ((t * γ) • r) ≤ G * A := by
    rw [sum_norm_sq_smul5, norm_mul, mul_pow]
    have : ‖t‖ ^ 2 ≤ 1 := by nlinarith
    calc ‖t‖ ^ 2 * G * normSq2 r ≤ 1 * G * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right this hGNonneg) hnr (sum_norm_sq_nonneg21 r) (by positivity)
      _ = G * A := by ring
  have h1 : normSq2 (q - γ • x) ≤ 2 * normSq2 q + 2 * (G * A) := by linarith [sum_norm_sq_sub_le q (γ • x)]
  have h2 : normSq2 (u - γ • v) ≤ 2 * normSq2 u + 2 * (G * A) := by linarith [sum_norm_sq_sub_le u (γ • v)]
  have h3 : normSq2 (k - γ • w - (t * γ) • r) ≤ 4 * normSq2 k + 6 * (G * A) := by
    linarith [sum_norm_sq_sub_le (k - γ • w) ((t * γ) • r), sum_norm_sq_sub_le k (γ • w)]
  have hASNonneg : 0 ≤ A * S := mul_nonneg hANonneg hS0
  have hSumLe : normSq2 p + normSq2 (q - γ • x) + normSq2 (u - γ • v) + normSq2 (k - γ • w - (t * γ) • r) ≤ (4 + 10 * A) * S := by
    have e : (4 + 10 * A) * S = 4 * S + 10 * (A * S) := by ring
    rw [e]; linarith
  have hTwoLe : normSq2 p + normSq2 (q - γ • x) ≤ (4 + 10 * A) * S := by
    linarith [sum_norm_sq_nonneg21 (u - γ • v), sum_norm_sq_nonneg21 (k - γ • w - (t * γ) • r)]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * (4 + 10 * A) + 32 * A + 1 := ⟨_, rfl⟩
  rw [← hK₀] at hRemainder
  have hCS : 0 ≤ (4 + 10 * A) * S := by positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, N₃ = normSq2 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) -
      (normSq2 p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
        (‖t‖ ^ 2 * normSq2 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re)) := ⟨_, rfl⟩
  have hExpand := QuadraticExpansionRemainders.cubic_vector_sq_norm_remainder_le p (q - γ • x) (u - γ • v) (k - γ • w - (t * γ) • r) t htLeOne
  rw [← hN₃] at hExpand
  obtain ⟨d₃, hd₃⟩ : ∃ d₃ : ℝ, d₃ = normSq2 (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (normSq2 x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * normSq2 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re)) := ⟨_, rfl⟩
  have hExpandX := QuadraticExpansionRemainders.cubic_vector_sq_norm_remainder_le x v w r t htLeOne
  rw [← hd₃] at hExpandX
  have hReAux2 : ∀ z : ℂ, ∀ a b : ComplexVec N, ∀ j : ℕ, |2 * (z ^ j * (star a ⬝ᵥ b)).re| ≤ 2 * ‖z‖ ^ j * (normSq2 a + normSq2 b) := by
    intro z a b j
    rw [abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_star_dot_le_sq_norm_add a b) (by positivity)
  have hTailQ := hReAux2 t p (q - γ • x) 1
  have hTailU := hReAux2 t p (u - γ • v) 2
  have hTailXV := hReAux2 t x v 1
  have hTailXW := hReAux2 t x w 2
  simp only [pow_one] at hTailQ hTailXV
  have hCubeNonneg : 0 ≤ ‖t‖ ^ 3 := by positivity
  have hSqNonneg : 0 ≤ ‖t‖ ^ 2 := by positivity
  have hx0 := sum_norm_sq_nonneg21 x
  have hv0 := sum_norm_sq_nonneg21 v
  obtain ⟨weightedBound, hBoundDef⟩ : ∃ weightedBound : ℝ, weightedBound = (4 + 10 * A) * S := ⟨_, rfl⟩
  rw [← hBoundDef] at hSumLe hTwoLe hCS
  have hK1 : 8 * weightedBound ≤ K₀ * S := by
    have e : K₀ * S = 8 * weightedBound + 32 * (A * S) + S := by rw [hK₀, hBoundDef]; ring
    rw [e]; linarith
  have hTwoBound : 2 * weightedBound ≤ K₀ * S := by linarith
  have hK2 : 4 * A ≤ K₀ := by rw [hK₀]; linarith
  have hp1 : normSq2 p ≤ K₀ * S := by linarith
  have hThreeLe : normSq2 p + normSq2 (q - γ • x) + normSq2 (u - γ • v) ≤ weightedBound := by
    linarith [sum_norm_sq_nonneg21 (k - γ • w - (t * γ) • r)]
  have hm1 := mul_le_mul_of_nonneg_left hTwoLe hNormT
  have hTwiceConstScaled := mul_le_mul_of_nonneg_left hTwoBound hNormT
  have hNPowScaled := mul_le_mul_of_nonneg_left hThreeLe hSqNonneg
  have hTwiceConstTMul := mul_le_mul_of_nonneg_left hTwoBound hSqNonneg
  have hUpperCubic := mul_le_mul_of_nonneg_left hSumLe hCubeNonneg
  have hK1Cubic := mul_le_mul_of_nonneg_left hK1 hCubeNonneg
  have hxv : normSq2 x + normSq2 v ≤ 2 * A := by linarith
  have hXVScaled := mul_le_mul_of_nonneg_left hxv hNormT
  have hK2Scaled := mul_le_mul_of_nonneg_left hK2 hNormT
  have hxw : normSq2 v + 2 * (normSq2 x + normSq2 w) ≤ 5 * A := by linarith
  have hXWScaled := mul_le_mul_of_nonneg_left hxw hSqNonneg
  have hFiveAQuadLe : 5 * A * ‖t‖ ^ 2 ≤ K₀ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) hSqNonneg
  have hNormSqSumLe : normSq2 x + normSq2 v + normSq2 w + normSq2 r ≤ 4 * A := by linarith
  have hCubicScaled := mul_le_mul_of_nonneg_left hNormSqSumLe hCubeNonneg
  have hThirtyTwoACubicLe : 32 * A * ‖t‖ ^ 3 ≤ K₀ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) hCubeNonneg
  obtain ⟨hpos, hQuadIneq⟩ := hRemainder (normSq2 p) (2 * (t * (star p ⬝ᵥ (q - γ • x))).re)
    (‖t‖ ^ 2 * normSq2 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) N₃
    (normSq2 x) (2 * (t * (star x ⬝ᵥ v)).re) (‖t‖ ^ 2 * normSq2 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) d₃ S ‖t‖ hS0 hNormT htLeTau hGammaBound
    (by rw [abs_of_nonneg hp0]; exact hp1)
    (by refine hTailQ.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hSqNonneg, abs_of_nonneg (sum_norm_sq_nonneg21 _)]
      have := mul_nonneg hSqNonneg hp0
      have := mul_nonneg hSqNonneg (sum_norm_sq_nonneg21 (q - γ • x))
      linarith)
    (by refine hExpand.trans ?_; linarith)
    (by refine hTailXV.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hSqNonneg, abs_of_nonneg hv0]
      linarith)
    (by refine hExpandX.trans ?_; linarith)
  have hsum : normSq2 p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
      (‖t‖ ^ 2 * normSq2 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) + N₃ =
      normSq2 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) := by
    rw [hN₃]; ring
  have hExpandNormSq : normSq2 x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * normSq2 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) + d₃ =
      normSq2 (x + t • v + t ^ 2 • w + t ^ 3 • r) := by
    rw [hd₃]; ring
  rw [hsum, hExpandNormSq] at hQuadIneq
  have hx' : 0 < normSq2 x := hm.trans_le hGammaBound
  have hFormulaEq : energyMixedCoeff x v p q γ = (normSq2 (q - γ • x) + ‖star x ⬝ᵥ v / (normSq2 x : ℂ)‖ ^ 2 * normSq2 p -
      2 * (star x ⬝ᵥ v / (normSq2 x : ℂ) * star (star p ⬝ᵥ (q - γ • x))).re -
      (normSq2 x * normSq2 v - ‖star x ⬝ᵥ v‖ ^ 2) / normSq2 x ^ 2 * normSq2 p) / normSq2 x := by
    rw [energyMixedCoeff, sq_norm_sub_smul_eq]; rfl
  rw [energyLinearCoeff, energyQuadraticCoeff, hFormulaEq, ← quotient_second_order_regroup2 t _ _ _ _ _ _ _ _ hx']
  have := le_abs_self (normSq2 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) /
      normSq2 (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (normSq2 p / normSq2 x + (2 * (t * (star p ⬝ᵥ (q - γ • x))).re / normSq2 x - normSq2 p * (2 * (t * (star x ⬝ᵥ v)).re) / normSq2 x ^ 2) +
        ((‖t‖ ^ 2 * normSq2 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) / normSq2 x -
          2 * (t * (star p ⬝ᵥ (q - γ • x))).re * (2 * (t * (star x ⬝ᵥ v)).re) / normSq2 x ^ 2 +
          normSq2 p * ((2 * (t * (star x ⬝ᵥ v)).re) ^ 2 / normSq2 x ^ 3 -
            (‖t‖ ^ 2 * normSq2 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) / normSq2 x ^ 2))))
  linarith


private lemma sq_norm_le_dim_mul_norm_sq2 (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  unfold normSq2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := by
        gcongr with i; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma gaussian_witness_sq_norm_lower_bound {n : ℕ} {C : Cone N n} {T : ℝ} {X : ℂ → ComplexVec N} {B L}
    (h : C.IsBoundedDualFrame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 / ((N + 1) * max T 1) ^ 2 ≤ normSq2 (X z) := by
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using (h.1 z hz).2 0 0
  have hL : ‖L z‖ ≤ T := h.2.2.2.2.1 z hz
  have hEntryBound : ∀ i, ‖L z 0 i‖ ≤ T := fun i => ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans hL
  have hle : 1 ≤ N * T * ‖X z‖ := by
    calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by simp [h1]
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
          gcongr with i
          rw [norm_mul]
          exact mul_le_mul (hEntryBound i) (norm_le_pi_norm (X z) i) (norm_nonneg _) ((norm_nonneg _).trans (hEntryBound i))
      _ = N * T * ‖X z‖ := by simp [mul_assoc]
  have hc : 0 < ((N : ℝ) + 1) * max T 1 := by positivity
  have hNTLeMax : (N : ℝ) * T ≤ (N + 1) * max T 1 := by
    have : T ≤ max T 1 := le_max_left _ _
    have : (1 : ℝ) ≤ max T 1 := le_max_right _ _
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hX : 1 ≤ (N + 1) * max T 1 * ‖X z‖ := by
    nlinarith [norm_nonneg (X z)]
  have hX' : 1 / ((N + 1) * max T 1) ≤ ‖X z‖ := by
    rw [div_le_iff₀ hc]; linarith
  calc 1 / ((N + 1) * max T 1) ^ 2 = (1 / ((N + 1) * max T 1)) ^ 2 := by rw [one_div_pow]
    _ ≤ ‖X z‖ ^ 2 := by gcongr
    _ ≤ normSq2 (X z) := norm_sq_le_sum_norm_sq8 _

private lemma continuousAt_sq_norm {f : ℂ → ComplexVec N} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => normSq2 (f x)) z :=
  continuous_sum_norm_sq5.continuousAt.comp hf

private lemma continuousAt_star_dotProduct {f g : ℂ → ComplexVec N} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun x => star (f x) ⬝ᵥ g x) z := by
  unfold dotProduct
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).continuousAt.comp hf).star).mul ((continuous_apply i).continuousAt.comp hg)

private lemma continuousOn_energy_coefficients {X V W : ℂ → ComplexVec N} {a : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hNormSqPos3 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < normSq2 (X z)) :
    ContinuousOn (fun z => energyLinearCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => energyQuadraticCoeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z))
      (closedBall 0 1) ∧
    ContinuousOn (fun z => energyMixedCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (closedBall 0 1) := by
  have key : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContinuousAt (fun z => energyLinearCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => energyQuadraticCoeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) z ∧
      ContinuousAt (fun z => energyMixedCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => normSq2 (deriv X z) / normSq2 (X z)) z := by
    intro z hz
    have h0 : normSq2 (X z) ≠ 0 := (hNormSqPos3 z hz).ne'
    have hNormSqNeZero : (normSq2 (X z) : ℂ) ≠ 0 := by exact_mod_cast h0
    have hXCont : ContinuousAt X z := (hX z hz).continuousAt
    have hVCont : ContinuousAt V z := (hV z hz).continuousAt
    have hWCont : ContinuousAt W z := (hW z hz).continuousAt
    have hDerivXCont : ContinuousAt (deriv X) z := (hX z hz).deriv.continuousAt
    have hDerivVCont : ContinuousAt (deriv V) z := (hV z hz).deriv.continuousAt
    have hDerivWCont : ContinuousAt (deriv W) z := (hW z hz).deriv.continuousAt
    have ca' : ContinuousAt (deriv a) z := (ha z hz).deriv.continuousAt
    have hNormSqXCont := continuousAt_sq_norm hXCont
    have hNormSqDerivXCont := continuousAt_sq_norm hDerivXCont
    have hDotXVCont := continuousAt_star_dotProduct hXCont hVCont
    have hDotXWCont := continuousAt_star_dotProduct hXCont hWCont
    have d1 := continuousAt_star_dotProduct hDerivXCont (hDerivVCont.sub (ca'.smul hXCont))
    have d2 := continuousAt_star_dotProduct hDerivXCont (hDerivWCont.sub (ca'.smul hVCont))
    have cn : ContinuousAt (fun x => (normSq2 (X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp hNormSqXCont
    have cp : ContinuousAt (fun x => (normSq2 (deriv X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp hNormSqDerivXCont
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold energyLinearCoeff
      exact ((continuousAt_const.mul d1).div cn hNormSqNeZero).sub
        (((continuousAt_const.mul cp).mul hDotXVCont).div (cn.pow 2) (pow_ne_zero 2 hNormSqNeZero))
    · unfold energyQuadraticCoeff
      exact ((((continuousAt_const.mul d2).div cn hNormSqNeZero).sub
        (((continuousAt_const.mul d1).mul hDotXVCont).div (cn.pow 2) (pow_ne_zero 2 hNormSqNeZero))).add
        (((continuousAt_const.mul cp).mul (hDotXVCont.pow 2)).div (cn.pow 3) (pow_ne_zero 3 hNormSqNeZero))).sub
        (((continuousAt_const.mul cp).mul hDotXWCont).div (cn.pow 2) (pow_ne_zero 2 hNormSqNeZero))
    · unfold energyMixedCoeff projectiveMetricSq
      refine ContinuousAt.div ?_ hNormSqXCont h0
      refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ hNormSqDerivXCont)
      · exact continuousAt_sq_norm ((hDerivVCont.sub (ca'.smul hXCont)).sub ((hDotXVCont.div cn hNormSqNeZero).smul hDerivXCont))
      · exact ((hNormSqXCont.mul (continuousAt_sq_norm hVCont)).sub (hDotXVCont.norm.pow 2)).div (hNormSqXCont.pow 2) (pow_ne_zero 2 h0)
    · exact hNormSqDerivXCont.div hNormSqXCont h0
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2.1.continuousWithinAt,
    fun z hz => (key z hz).2.2.1.continuousWithinAt, fun z hz => (key z hz).2.2.2.continuousWithinAt⟩

private lemma integrable_on_ball_of_continuous_on_closed {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrableOn_deriv_sq_norms {f : ℂ → ComplexVec N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => normSq2 (deriv f z)) (ball 0 1) ∧ IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have c : ContinuousOn (deriv f) (closedBall 0 1) := hf.deriv.continuousOn
  exact ⟨integrable_on_ball_of_continuous_on_closed (continuous_sum_norm_sq5.comp_continuousOn c),
    integrable_on_ball_of_continuous_on_closed ((continuous_norm.comp_continuousOn c).pow 2)⟩

private lemma integral_sq_norm_deriv_le_dim_mul {T : ℝ} {f : ℂ → ComplexVec N} (hf : isBoundedAnalyticDisk T f) :
    ∫ z in ball (0 : ℂ) 1, normSq2 (deriv f z) ≤ N * T := by
  obtain ⟨h1, h2⟩ := integrableOn_deriv_sq_norms hf.1
  calc ∫ z in ball (0 : ℂ) 1, normSq2 (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono h1 (h2.const_mul _) fun z => sq_norm_le_dim_mul_norm_sq2 _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hf.2.2 (Nat.cast_nonneg _)

private lemma circleAverage_re_quadratic (b : ℝ) (linCoeff3 quadCoeff : ℂ) (s : ℝ) :
    Real.circleAverage (fun t => b + (t * linCoeff3).re + (t ^ 2 * quadCoeff).re) 0 s = b := by
  set g : ℂ → ℂ := fun t => (b : ℂ) + t * linCoeff3 + t ^ 2 * quadCoeff with hg
  have hd : Differentiable ℂ g := by fun_prop
  have e : (fun t : ℂ => b + (t * linCoeff3).re + (t ^ 2 * quadCoeff).re) = Complex.reCLM ∘ g := by
    funext t; simp [g]
  rw [e, ContinuousLinearMap.circleAverage_comp_comm _ (hd.continuous.continuousOn.circleIntegrable'),
    hd.diffContOnCl.circleAverage]
  simp [g]

private lemma deriv_cubic_disc_perturbation {X V W R Y : ℂ → ComplexVec N} (t : ℂ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (hR : AnalyticOnNhd ℂ R (closedBall 0 1))
    (hY : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv Y z = deriv X z + t • deriv V z + t ^ 2 • deriv W z + t ^ 3 • deriv R z := by
  have hzClosedBall2 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have heq : Y =ᶠ[𝓝 z] fun z => X z + t • V z + t ^ 2 • W z + t ^ 3 • R z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hY w (ball_subset_closedBall hw)
  rw [heq.deriv_eq]
  exact ((((hX z hzClosedBall2).differentiableAt.hasDerivAt.add ((hV z hzClosedBall2).differentiableAt.hasDerivAt.const_smul t)).add
    ((hW z hzClosedBall2).differentiableAt.hasDerivAt.const_smul (t ^ 2))).add
      ((hR z hzClosedBall2).differentiableAt.hasDerivAt.const_smul (t ^ 3))).deriv

private lemma disc_energy_exp_smul_eq_integral (a : ℂ → ℂ) (Y : ℂ → ComplexVec N) (t : ℂ)
    (hY : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Y z) (ha : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z) :
    diskEnergy (fun z => exp (-t * a z) • Y z) =
      ∫ z in ball (0 : ℂ) 1, normSq2 (deriv Y z - (t * deriv a z) • Y z) / normSq2 (Y z) := by
  unfold diskEnergy
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have h1 : HasDerivAt (fun z => exp (-t * a z)) (exp (-t * a z) * (-t * deriv a z)) z :=
    ((ha z hz).hasDerivAt.const_mul (-t)).cexp
  have hd : HasDerivAt (fun z => exp (-t * a z) • Y z) (exp (-t * a z) • (deriv Y z - (t * deriv a z) • Y z)) z := by
    convert h1.smul (hY z hz).hasDerivAt using 1
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  simp only [hd.deriv, sum_norm_sq_smul5]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_ne_zero _)))

private lemma continuousOn_rescaled_disc_energy {ρ s : ℝ} {Y : ℂ → ℂ → ComplexVec N} {a : ℂ → ℂ}
    (hY : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ≠ 0)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hsLtRho2 : s < ρ) :
    ContinuousOn (fun t => diskEnergy fun z => exp (-t * a z) • Y t z) (sphere 0 s) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [sphere_eq_empty_of_neg hs]
    exact continuousOn_empty _
  set F : ℂ × ℂ → ComplexVec N := fun p => Y p.1 p.2 with hFDef
  have hsub : ∀ t ∈ sphere (0 : ℂ) s, t ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    rw [mem_ball_zero_iff]
    linarith
  have hBallProp : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      HasDerivAt (Y t) (fderiv ℂ F (t, z) (0, 1)) z := by
    intro t ht z hz
    have h1 : HasDerivAt (fun z : ℂ => (t, z)) ((0 : ℂ), (1 : ℂ)) z :=
      (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
    exact (hY t ht z hz).1.differentiableAt.hasFDerivAt.comp_hasDerivAt z h1
  have hda : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  set G : ℂ × ℂ → ℝ := fun q => normSq2 (fderiv ℂ F q (0, 1) - (q.1 * deriv a q.2) • F q) / normSq2 (F q) with hGEq2
  have hG : ContinuousOn G (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) := by
    intro q hq
    have h1 : q.1 ∈ ball (0 : ℂ) ρ := hsub _ hq.1
    have h2 : q.2 ∈ closedBall (0 : ℂ) 1 := hq.2
    have hA : AnalyticAt ℂ F q := (hY q.1 h1 q.2 h2).1
    have hFc : ContinuousAt F q := hA.continuousAt
    have hPartialDerivCont : ContinuousAt (fun q => fderiv ℂ F q (0, 1)) q :=
      hA.fderiv.continuousAt.clm_apply continuousAt_const
    have hac : ContinuousWithinAt (fun q : ℂ × ℂ => deriv a q.2) (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) q :=
      (hda q.2 h2).comp continuousAt_snd.continuousWithinAt (fun q hq => hq.2)
    exact (continuous_sum_norm_sq5.continuousAt.comp_continuousWithinAt (hPartialDerivCont.continuousWithinAt.sub
      ((continuousAt_fst.continuousWithinAt.mul hac).smul hFc.continuousWithinAt))).div
      (continuous_sum_norm_sq5.continuousAt.comp_continuousWithinAt hFc.continuousWithinAt)
      (sum_norm_sq_ne_zero (hY q.1 h1 q.2 h2).2)
  obtain ⟨Cb, hCbBound⟩ := ((isCompact_sphere (0 : ℂ) s).prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG
  have heq : EqOn (fun t => diskEnergy fun z => exp (-t * a z) • Y t z) (fun t => ∫ z in ball (0 : ℂ) 1, G (t, z))
      (sphere 0 s) := by
    intro t ht
    have htBall := hsub t ht
    simp only
    rw [disc_energy_exp_smul_eq_integral a (Y t) t (fun z hz => (hBallProp t htBall z (ball_subset_closedBall hz)).differentiableAt)
      (fun z hz => (ha z (ball_subset_closedBall hz)).differentiableAt)]
    refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    simp only [hGEq2, hFDef, (hBallProp t htBall z (ball_subset_closedBall hz)).deriv]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_of_dominated (bound := fun _ => Cb) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · exact (hG.comp (by fun_prop : Continuous fun z : ℂ => (t, z)).continuousOn
      (fun z hz => ⟨ht, ball_subset_closedBall hz⟩)).aestronglyMeasurable measurableSet_ball
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz => hCbBound (t, z) ⟨ht, ball_subset_closedBall hz⟩)
  · exact integrableOn_const
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz =>
      hG.comp (by fun_prop : Continuous fun t : ℂ => (t, z)).continuousOn
        (fun t ht => ⟨ht, ball_subset_closedBall hz⟩))

theorem circleAverage_disc_energy_upper_bound : RescaledEnergyVariationBound := by
  intro N n C ρ T hρ η hη
  set m : ℝ := 1 / ((N + 1) * max T 1) ^ 2 with hValMul
  have hm : 0 < m := by
    have : 0 < ((N : ℝ) + 1) * max T 1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
    positivity
  obtain ⟨K, s₀, hK, hs₀, hKBound⟩ := exists_uniform_cubic_remainder_bound N T m hm
  set Q : ℝ := K * (4 * N * T + T) with hQ
  have hε : 0 < min ρ (min s₀ (η / (|Q| + 1))) := lt_min hρ (lt_min hs₀ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  obtain ⟨hs0, hsLtMin⟩ := hs
  have hsLtRho2 : s < ρ := lt_of_lt_of_le hsLtMin (min_le_left _ _)
  have hsLeS0 : s ≤ s₀ := (lt_of_lt_of_le hsLtMin ((min_le_right _ _).trans (min_le_left _ _))).le
  have hsQLeEta : s * Q ≤ η := by
    have h1 : s < η / (|Q| + 1) := lt_of_lt_of_le hsLtMin ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : s * (|Q| + 1) < η := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [le_abs_self Q, abs_nonneg Q]
  intro X B L V Y a hF hV hY ha hAssump
  obtain ⟨hFApplied, hBAux, hBb, hLUpper⟩ := hF
  obtain ⟨hYAux, W, R, hFrame, hR⟩ := hY
  have hNormSqPos3 : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ normSq2 (X z) := fun z hz =>
    gaussian_witness_sq_norm_lower_bound ⟨hFApplied, hBAux, hBb, hLUpper⟩ hz
  have hNormSqXPos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < normSq2 (X z) := fun z hz => hm.trans_le (hNormSqPos3 z hz)
  have hcont : ContinuousOn (fun t => diskEnergy fun z => exp (-t * a z) • Y t z) (sphere 0 s) :=
    continuousOn_rescaled_disc_energy (fun t ht z hz => ⟨(hYAux t ht z hz).1, (hYAux t ht z hz).2.1⟩) ha hsLtRho2
  have hint : CircleIntegrable (fun t => diskEnergy fun z => exp (-t * a z) • Y t z) 0 s :=
    hcont.circleIntegrable hs0.le
  refine ⟨hint, ?_⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₀⟩ := continuousOn_energy_coefficients hBAux.1 hV.1 hFrame.1 ha hNormSqXPos
  set linCoeff3 : ℂ := ∫ z in ball (0 : ℂ) 1, energyLinearCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z) with hℓ₁
  set quadCoeff : ℂ := ∫ z in ball (0 : ℂ) 1,
    energyQuadraticCoeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z) with hℓ₂
  set b : ℝ := diskEnergy X + s ^ 2 * (energySecondVariation X V a + η) with hb
  have hADiff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z := fun z hz =>
    (ha z (ball_subset_closedBall hz)).differentiableAt
  have hI₁ : IntegrableOn (fun z => energyLinearCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed hc₁
  have hI₂ : IntegrableOn
      (fun z => energyQuadraticCoeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed hc₂
  have hI₃ : IntegrableOn (fun z => energyMixedCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed hc₃
  have hI₀ : IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed hc₀
  have hDerivASqIntegrable : IntegrableOn (fun z => ‖deriv a z‖ ^ 2) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed ((ha.deriv.continuousOn).norm.pow 2)
  have key : ∀ t ∈ sphere (0 : ℂ) |s|, (diskEnergy fun z => exp (-t * a z) • Y t z) ≤
      b + (t * linCoeff3).re + (t ^ 2 * quadCoeff).re := by
    intro t ht
    have hNormTEq : ‖t‖ = s := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
    have htBall : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, hNormTEq]; exact hsLtRho2
    obtain ⟨hRb, hRSnd, -, -⟩ := hR t htBall
    have hYtDiff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (Y t) z := fun z hz =>
      ((hYAux t htBall z (ball_subset_closedBall hz)).1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [disc_energy_exp_smul_eq_integral a (Y t) t hYtDiff hADiff]
    have hIS := integrableOn_deriv_sq_norms hBAux.1
    have hVIntegrable := integrableOn_deriv_sq_norms hV.1
    have hWIntegrable := integrableOn_deriv_sq_norms hFrame.1
    have hIR := integrableOn_deriv_sq_norms hRb.1
    have hRatioBound : ∀ z ∈ ball (0 : ℂ) 1, normSq2 (deriv (Y t) z - (t * deriv a z) • Y t z) / normSq2 (Y t z) ≤
        normSq2 (deriv X z) / normSq2 (X z) + (t * energyLinearCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
          (t ^ 2 * energyQuadraticCoeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
          ‖t‖ ^ 2 * energyMixedCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
          K * ‖t‖ ^ 3 * (normSq2 (deriv X z) + normSq2 (deriv V z) + normSq2 (deriv W z) + normSq2 (deriv (R t) z) +
            ‖deriv a z‖ ^ 2) := by
      intro z hz
      have hzClosedBall2 := ball_subset_closedBall hz
      rw [deriv_cubic_disc_perturbation t hBAux.1 hV.1 hFrame.1 hRb.1 hRSnd hz, hRSnd z hzClosedBall2]
      exact hKBound _ _ _ _ _ _ _ _ _ _ (hBAux.2.1 z hzClosedBall2) (hV.2.1 z hzClosedBall2) (hFrame.2.1 z hzClosedBall2) (hRb.2.1 z hzClosedBall2)
        (hNormSqPos3 z hzClosedBall2) (hNormTEq ▸ hsLeS0)
    have hReAux2 : ∀ (c : ℂ) (f : ℂ → ℂ), IntegrableOn f (ball 0 1) →
        ∫ z in ball (0 : ℂ) 1, (c * f z).re = (c * ∫ z in ball (0 : ℂ) 1, f z).re := by
      intro c f hf
      rw [← integral_const_mul]
      exact integral_re (hf.const_mul c)
    calc (∫ z in ball (0 : ℂ) 1, normSq2 (deriv (Y t) z - (t * deriv a z) • Y t z) / normSq2 (Y t z))
        ≤ ∫ z in ball (0 : ℂ) 1, (normSq2 (deriv X z) / normSq2 (X z) +
            (t * energyLinearCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
            (t ^ 2 * energyQuadraticCoeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
            ‖t‖ ^ 2 * energyMixedCoeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
            K * ‖t‖ ^ 3 * (normSq2 (deriv X z) + normSq2 (deriv V z) + normSq2 (deriv W z) + normSq2 (deriv (R t) z) +
              ‖deriv a z‖ ^ 2)) := by
          refine integral_mono_of_nonneg ?_ ?_ ?_
          · exact ae_restrict_of_forall_mem measurableSet_ball fun z _ =>
              div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
          · exact ((((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add
              (hI₃.const_mul _)).add ((((((hIS.1.add hVIntegrable.1).add hWIntegrable.1).add hIR.1).add hDerivASqIntegrable)).const_mul _))
          · exact ae_restrict_of_forall_mem measurableSet_ball hRatioBound
      _ = diskEnergy X + (t * linCoeff3).re + (t ^ 2 * quadCoeff).re + ‖t‖ ^ 2 * energySecondVariation X V a +
            K * ‖t‖ ^ 3 * ((∫ z in ball (0 : ℂ) 1, normSq2 (deriv X z)) + (∫ z in ball (0 : ℂ) 1, normSq2 (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, normSq2 (deriv W z)) + (∫ z in ball (0 : ℂ) 1, normSq2 (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) := by
          rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
            integral_add, integral_add, integral_add, integral_add, hReAux2 t _ hI₁, hReAux2 (t ^ 2) _ hI₂]
          · rfl
          all_goals first
            | exact hI₀ | exact (hI₁.const_mul t).re | exact (hI₂.const_mul (t ^ 2)).re
            | exact hI₃.const_mul _ | exact hIS.1 | exact hVIntegrable.1 | exact hWIntegrable.1 | exact hIR.1 | exact hDerivASqIntegrable
            | exact hIS.1.add hVIntegrable.1 | exact (hIS.1.add hVIntegrable.1).add hWIntegrable.1 | exact ((hIS.1.add hVIntegrable.1).add hWIntegrable.1).add hIR.1
            | exact (((((hIS.1.add hVIntegrable.1).add hWIntegrable.1).add hIR.1).add hDerivASqIntegrable)).const_mul _
            | exact hI₀.add (hI₁.const_mul t).re | exact (hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re
            | exact ((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add (hI₃.const_mul _)
      _ ≤ b + (t * linCoeff3).re + (t ^ 2 * quadCoeff).re := by
          have h1 := integral_sq_norm_deriv_le_dim_mul hBAux
          have h2 := integral_sq_norm_deriv_le_dim_mul hV
          have h3 := integral_sq_norm_deriv_le_dim_mul hFrame
          have h4 := integral_sq_norm_deriv_le_dim_mul hRb
          rw [hNormTEq, hb]
          have h5 : K * s ^ 3 * ((∫ z in ball (0 : ℂ) 1, normSq2 (deriv X z)) + (∫ z in ball (0 : ℂ) 1, normSq2 (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, normSq2 (deriv W z)) + (∫ z in ball (0 : ℂ) 1, normSq2 (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) ≤ K * s ^ 3 * (4 * N * T + T) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hCubicLeEta : K * s ^ 3 * (4 * N * T + T) ≤ s ^ 2 * η := by
            have : K * s ^ 3 * (4 * N * T + T) = s ^ 2 * (s * Q) := by rw [hQ]; ring
            rw [this]; exact mul_le_mul_of_nonneg_left hsQLeEta (by positivity)
          nlinarith
  calc Real.circleAverage (fun t => diskEnergy fun z => exp (-t * a z) • Y t z) 0 s
      ≤ Real.circleAverage (fun t => b + (t * linCoeff3).re + (t ^ 2 * quadCoeff).re) 0 s :=
        Real.circleAverage_mono hint (ContinuousOn.circleIntegrable' (by fun_prop)) key
    _ = b := circleAverage_re_quadratic b linCoeff3 quadCoeff s

end ArithmeticCore.Hyperbolic2
