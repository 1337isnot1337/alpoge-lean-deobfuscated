/- Reading edition
Derives rescaling, support, logarithmic, and inverse-power estimates from wide scale
hypotheses and combines them into simultaneous bounds for approximation errors and sizes.
-/

module

public import P.AuxiliaryBounds.B.BandApproximantHypotheses

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.WideScaleEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates
theorem self_le_cube {T : ℝ} (hT : 100 ≤ T) : T ≤ T ^ 3 := by
  nlinarith [mul_pos (by linarith : (0:ℝ) < T) (by linarith : (0:ℝ) < T)]

theorem two_mul_and_cube_le_scaled_pow {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (c : ℕ) :
    2 * T ≤ (β * T) ^ (c + 3) ∧ T ^ 3 ≤ (β * T) ^ (c + 3) := by
  have h0 : (0:ℝ) ≤ T := by linarith
  have h1 : T ≤ β * T := by nlinarith
  have h3 : T ^ 3 ≤ (β * T) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : (β * T) ^ 3 ≤ (β * T) ^ (c + 3) := pow_le_pow_right₀ (by nlinarith) (by omega)
  refine ⟨?_, h3.trans h4⟩
  have hTSqLower : 100 * T ≤ T * T := by nlinarith
  have h5 : T ^ 3 = T * T * T := by ring
  have hTwiceTLeTCube : 2 * T ≤ T ^ 3 := by nlinarith
  linarith

theorem inv_pow_le_inv_cube {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) : (T ^ (3 * cS + 3))⁻¹ ≤ 1 / T ^ 3 := by
  rw [one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))

theorem inv_pow_le_scaled_inv_fourth {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) :
    (T ^ (4 * (3 * cS + 30) + 4))⁻¹ ≤ ((T ^ (3 * cS + 3))⁻¹ / T ^ 3) ^ 4 := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))

theorem inv_pow_thirty_and_fourth_bounds {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) :
    (T ^ 30)⁻¹ ≤ 1 / (2 * T) ∧ (T ^ (12 * cS + 130))⁻¹ ≤ ((T ^ 30)⁻¹ / (2 * T)) ^ 4 := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have h0 : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_⟩
  · rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have : 2 * T ≤ T ^ 2 := by nlinarith
    exact this.trans (pow_le_pow_right₀ h1 (by norm_num))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have hSixteenLeTSixth : (16:ℝ) ≤ T ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 6
      norm_num at this; linarith
    calc (T ^ 30 * (2 * T)) ^ 4 = 16 * T ^ 124 := by ring
      _ ≤ T ^ 6 * T ^ 124 := by gcongr
      _ = T ^ 130 := by ring
      _ ≤ T ^ (12 * cS + 130) := pow_le_pow_right₀ h1 (by omega)

theorem wideScaleParameters_mono_exponent {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : GridSizeBounds c sc g sc.T) (hc : c' ≤ c) :
    GridSizeBounds c' sc g sc.T := by
  obtain ⟨hK, hE, hPowLeBeta3, hlo, hΛ, hScaleCondition4, hPrimeBounds4, hY⟩ := h
  have hOneLeT16 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBeta6 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT16).trans hPowLeBeta3
  have hBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨hK, hE, (pow_le_pow_right₀ hOneLeT16 hc).trans hPowLeBeta3, (pow_le_pow_right₀ hBetaT hc).trans hlo,
    (pow_le_pow_right₀ hBetaT hc).trans hΛ, hScaleCondition4, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := hPrimeBounds4 P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hOneLeT16 hc)
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem wideScaleParameters_cube {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : GridSizeBounds c sc g sc.T) (hc : 3 * c' ≤ c) :
    GridSizeBounds c' sc g (sc.T ^ 3) := by
  obtain ⟨hK, hE, hPowLeBeta3, hlo, hΛ, hScaleCondition4, hPrimeBounds4, hY⟩ := h
  have hOneLeT16 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTCubeLower : sc.T ≤ sc.T ^ 3 := le_self_pow₀ hOneLeT16 (by norm_num)
  have hOneLeBeta6 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT16).trans hPowLeBeta3
  have hBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hBetaTCubeLeBetaTCubed : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
    rw [mul_pow]
    have : g.β ≤ g.β ^ 3 := le_self_pow₀ hOneLeBeta6 (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hBetaTCubePowLe : (g.β * sc.T ^ 3) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 3) ^ c' ≤ ((g.β * sc.T) ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) hBetaTCubeLeBetaTCubed _
      _ = (g.β * sc.T) ^ (3 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hBetaT hc
  have hTCubePowLeTPow : (sc.T ^ 3) ^ c' ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeT16 hc
  refine ⟨hK.trans hTCubeLower, hE.trans hTCubeLower, hTCubePowLeTPow.trans hPowLeBeta3, hBetaTCubePowLe.trans hlo, hBetaTCubePowLe.trans hΛ, hScaleCondition4, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := hPrimeBounds4 P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c')⁻¹ := inv_anti₀ (by positivity) hTCubePowLeTPow
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem bandConstant_support_between {g : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} {T lo : ℝ} (ha : g.IsBandConstant a) (hβ : 1 ≤ g.β)
    (hK : Real.exp (g.K * g.η) ≤ T) (hlo : g.β * T < lo) : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo := by
  intro m μ hNonzero
  by_cases hex : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨h1, h2⟩ := hμ
    have he0 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by have := g.eta_pos; positivity)
    refine ⟨lt_of_le_of_lt (by nlinarith) h1, lt_of_le_of_lt (h2.trans ?_) hlo⟩
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    refine (Real.exp_le_exp.2 ?_).trans hK
    have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right this g.eta_pos.le
  · simp only [not_exists, not_and] at hex
    exact absurd (ha.2 m μ hex) hNonzero

theorem wideScaleParameters_T_le_Y {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : GridSizeBounds c sc g sc.T) (hc : 1 ≤ c) : sc.T ≤ sc.Y := by
  obtain ⟨_, _, hPowLeBeta3, hlo, _, _, _, _⟩ := h
  have hOneLeT16 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBeta6 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT16).trans hPowLeBeta3
  have hBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hNonzero : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS
    have := sc.ω.weightSum3
    rw [hS, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P, hP⟩ := hNonzero
  obtain ⟨h1, h2⟩ := sc.bounded2 P hP
  calc sc.T ≤ g.β * sc.T := by nlinarith
    _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
    _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hBetaT hc
    _ ≤ sc.lo := hlo
    _ ≤ sc.Y := h1.trans h2

theorem mul_K_eta_le_log_modulus {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : GridSizeBounds c sc g sc.T) (hc : 1 ≤ c) {q : ℕ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) : sc.n * g.K * g.η ≤ Real.log q := by
  have hDerivedBound := wideScaleParameters_T_le_Y h hc
  obtain ⟨_, hE, hPowLeBeta3, _, _, _, _, _⟩ := h
  have hTPos4 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hOneLeT16 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBeta6 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT16).trans hPowLeBeta3
  have hBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hKEtaLeLogT : (g.K : ℝ) * g.η ≤ Real.log sc.T := (Real.le_log_iff_exp_le hTPos4).2 hE
  have hYPos : 0 < sc.Y := by linarith
  have hYPowPos : 0 < sc.Y ^ sc.n := pow_pos hYPos _
  have hYPowLeQ : sc.Y ^ sc.n ≤ q := le_trans (le_mul_of_one_le_right hYPowPos.le (one_le_pow₀ hBetaT)) hq
  calc (sc.n : ℝ) * g.K * g.η = sc.n * (g.K * g.η) := by ring
    _ ≤ sc.n * Real.log sc.T := mul_le_mul_of_nonneg_left hKEtaLeLogT (Nat.cast_nonneg _)
    _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left (Real.log_le_log hTPos4 hDerivedBound) (Nat.cast_nonneg _)
    _ = Real.log (sc.Y ^ sc.n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log hYPowPos hYPowLeQ

theorem sum_add_le_cube {σ : Type} [Fintype σ] {T : ℝ} (hT : 100 ≤ T) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (f g : σ → ℝ) (hf : ∀ α, f α ≤ T) (hg : ∀ α, g α ≤ T) : ∑ α, (f α + g α) ≤ T ^ 3 := by
  calc ∑ α, (f α + g α) ≤ ∑ _α : σ, 2 * T := Finset.sum_le_sum fun α _ => by linarith [hf α, hg α]
    _ = (Fintype.card σ : ℝ) * (2 * T) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ T * (2 * T) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ T * (T * T) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    _ = T ^ 3 := by ring



theorem scaled_ratio_pow_twenty_le_lambda {T β Λ : ℝ} {ch cS : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ) :
    ((β * T) ^ (2 * ch + 3 * cS + 40) / (T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ Λ := by
  have hTPos4 : (0:ℝ) ≤ T := by linarith
  have hTLeBetaT2 : T ≤ β * T := le_mul_of_one_le_left hTPos4 hβ
  have hx : 1 ≤ β * T := by linarith
  rw [div_inv_eq_mul]
  calc ((β * T) ^ (2 * ch + 3 * cS + 40) * T ^ (3 * cS + 3)) ^ 20
      ≤ ((β * T) ^ (2 * ch + 3 * cS + 40) * (β * T) ^ (3 * cS + 3)) ^ 20 := by gcongr
    _ = (β * T) ^ ((2 * ch + 3 * cS + 40 + (3 * cS + 3)) * 20) := by rw [← pow_add, ← pow_mul]
    _ ≤ (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) := pow_le_pow_right₀ hx (by omega)
    _ ≤ Λ := hΛ

theorem max_ratio_pow_twenty_le_lambda {T β Λ G e : ℝ} {ch cS : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ)
    (hGDivEPowLeLambda2 : (G / e) ^ 20 ≤ Λ) (he0 : 0 < e) (he : e ≤ (T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000))⁻¹) (hG : 0 ≤ G) :
    (max G ((β * T) ^ (2 * ch + 3 * cS + 40)) / (T ^ 30)⁻¹) ^ 20 ≤ Λ := by
  have hTPos4 : (0:ℝ) ≤ T := by linarith
  have hTLeBetaT2 : T ≤ β * T := le_mul_of_one_le_left hTPos4 hβ
  have hx : 1 ≤ β * T := by linarith
  have hTThirtyLeInvE : T ^ 30 ≤ e⁻¹ := by
    calc T ^ 30 ≤ T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = ((T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ e⁻¹ := inv_anti₀ he0 he
  rw [div_inv_eq_mul]
  rcases le_total G ((β * T) ^ (2 * ch + 3 * cS + 40)) with h | h
  · rw [max_eq_right h]
    calc ((β * T) ^ (2 * ch + 3 * cS + 40) * T ^ 30) ^ 20
        ≤ ((β * T) ^ (2 * ch + 3 * cS + 40) * (β * T) ^ 30) ^ 20 := by gcongr
      _ = (β * T) ^ ((2 * ch + 3 * cS + 40 + 30) * 20) := by rw [← pow_add, ← pow_mul]
      _ ≤ (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) := pow_le_pow_right₀ hx (by omega)
      _ ≤ Λ := hΛ
  · rw [max_eq_left h]
    calc (G * T ^ 30) ^ 20 ≤ (G * e⁻¹) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg hG (by positivity)) (mul_le_mul_of_nonneg_left hTThirtyLeInvE hG) 20
      _ = (G / e) ^ 20 := by rw [div_eq_mul_inv]
      _ ≤ Λ := hGDivEPowLeLambda2

theorem wide_scale_size_and_error_bounds {T β Λ : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) :
    8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
        Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * ch + 3 * cS + 40) ∧
    N * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
      ≤ (β * T) ^ (2 * ch + 3 * cS + 40) := by
  have hTPos4 : (0:ℝ) < T := by linarith
  have hOneLeT16 : (1:ℝ) ≤ T := by linarith
  have hTLeBetaT2 : T ≤ β * T := le_mul_of_one_le_left hTPos4.le hβ
  have hx1 : 1 ≤ β * T := hOneLeT16.trans hTLeBetaT2
  have hFourLeBetaT : 4 ≤ β * T := by linarith
  have hHundredLeBetaT : 100 ≤ β * T := by linarith
  have hTPowLeBetaTPow : ∀ a : ℕ, T ^ a ≤ (β * T) ^ a := fun a => pow_le_pow_left₀ hTPos4.le hTLeBetaT2 a
  have hR1 : (1:ℝ) ≤ T ^ ch := one_le_pow₀ hOneLeT16
  have hNCastNonneg : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hOneLeNCast : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hM : (N:ℝ) * (T ^ ch + 2) ≤ 9 * T ^ (ch + 1) := by
    calc (N:ℝ) * (T ^ ch + 2) ≤ (3 * T) * (3 * T ^ ch) := by gcongr; linarith
      _ = 9 * T ^ (ch + 1) := by ring
  have hNMulPowAddTwoPos : 0 < (N:ℝ) * (T ^ ch + 2) := by positivity
  have hLogRatioNonneg : 0 ≤ Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have h1 : (1:ℝ) ≤ T ^ (3 * cS + 30) := one_le_pow₀ hOneLeT16
    have h2 : (1:ℝ) ≤ 2 * (N * (T ^ ch + 2)) := by nlinarith
    nlinarith
  have hL : Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ 18 * T ^ (ch + 3 * cS + 31) := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    calc 2 * (N * (T ^ ch + 2)) * T ^ (3 * cS + 30) ≤ 2 * (9 * T ^ (ch + 1)) * T ^ (3 * cS + 30) := by gcongr
      _ = 18 * T ^ (ch + 3 * cS + 31) := by ring
  have hNB : (N:ℝ) * (β * T ^ ch) ≤ 3 * (β * T) ^ (2 * ch + 3 * cS + 36) := by
    calc (N:ℝ) * (β * T ^ ch) ≤ (3 * T) * (β * T ^ ch) := by gcongr
      _ = 3 * (β * T ^ (ch + 1)) := by ring
      _ ≤ 3 * (β ^ (ch + 1) * T ^ (ch + 1)) := by
          gcongr; exact le_self_pow₀ hβ (by omega)
      _ = 3 * (β * T) ^ (ch + 1) := by rw [mul_pow]
      _ ≤ 3 * (β * T) ^ (2 * ch + 3 * cS + 36) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) (by norm_num)
  have hLogTermBound : 2000 * (N:ℝ) * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
      ≤ (β * T) ^ (2 * ch + 3 * cS + 36) := by
    have hTCubeLower : (972000:ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3
      norm_num at this; linarith
    calc 2000 * (N:ℝ) * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
        ≤ 2000 * (3 * T) * (9 * T ^ (ch + 1)) * (18 * T ^ (ch + 3 * cS + 31)) := by gcongr
      _ = 972000 * T ^ (2 * ch + 3 * cS + 33) := by ring
      _ ≤ T ^ 3 * T ^ (2 * ch + 3 * cS + 33) := by gcongr
      _ = T ^ (2 * ch + 3 * cS + 36) := by ring
      _ ≤ (β * T) ^ (2 * ch + 3 * cS + 36) := hTPowLeBetaTPow _
  have hQ : (N:ℝ) * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
      Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * ch + 3 * cS + 37) := by
    calc _ ≤ 3 * (β * T) ^ (2 * ch + 3 * cS + 36) + (β * T) ^ (2 * ch + 3 * cS + 36) := add_le_add hNB hLogTermBound
      _ = 4 * (β * T) ^ (2 * ch + 3 * cS + 36) := by ring
      _ ≤ (β * T) * (β * T) ^ (2 * ch + 3 * cS + 36) := by gcongr
      _ = (β * T) ^ (2 * ch + 3 * cS + 37) := by ring
  have hSumNonneg : 0 ≤ (N:ℝ) * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
      Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hden : ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 = (8 * T ^ (9 * cS + 9))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, mul_inv, div_eq_mul_inv]
      norm_num
      rw [show (3 * cS + 3) * 3 = 9 * cS + 9 by ring]; ring
    rw [hden, div_inv_eq_mul]
    have hNCubeLe : (N:ℝ) ^ 3 ≤ 27 * T ^ 3 := by
      calc (N:ℝ) ^ 3 ≤ (3 * T) ^ 3 := pow_le_pow_left₀ hNCastNonneg hN 3
        _ = 27 * T ^ 3 := by ring
    have hBetaTCubeLower : (15552:ℝ) ≤ (β * T) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hHundredLeBetaT 3
      norm_num at this; linarith
    calc 8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
          Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) * (8 * T ^ (9 * cS + 9))
        ≤ 8 * (9 * T ^ (ch + 1)) * (27 * T ^ 3) * (β * T) ^ (2 * ch + 3 * cS + 37) * (8 * T ^ (9 * cS + 9)) := by
          gcongr
      _ = 15552 * T ^ (ch + 9 * cS + 13) * (β * T) ^ (2 * ch + 3 * cS + 37) := by ring
      _ ≤ (β * T) ^ 3 * (β * T) ^ (ch + 9 * cS + 13) * (β * T) ^ (2 * ch + 3 * cS + 37) := by
          gcongr
      _ = (β * T) ^ (3 * ch + 12 * cS + 53) := by ring
      _ ≤ (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := hΛ
  · have h1 : (N:ℝ) * (T ^ (3 * cS + 30))⁻¹ ≤ 1 / 20 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : T * T ≤ T ^ (3 * cS + 30) := by
        rw [← pow_two]; exact pow_le_pow_right₀ hOneLeT16 (by omega)
      nlinarith
    have h2 : (T ^ (3 * cS + 3))⁻¹ ≤ 1 / 10 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      have : T ≤ T ^ (3 * cS + 3) := le_self_pow₀ hOneLeT16 (by omega)
      norm_num; linarith
    linarith
  · have hsplit : (T ^ (3 * cS + 30))⁻¹ = (T ^ (3 * cS + 3))⁻¹ * (T ^ 27)⁻¹ := by
      rw [show 3 * cS + 30 = (3 * cS + 3) + 27 by ring, pow_add, mul_inv]
    have hRatioLeHalf : 41 * (N:ℝ) * (T ^ 27)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h3 : T * T * T ≤ T ^ 27 := by
        rw [show T * T * T = T ^ 3 by ring]; exact pow_le_pow_right₀ hOneLeT16 (by omega)
      have hTSqLower : 10000 ≤ T * T := by nlinarith
      nlinarith
    have hu : 0 < (T ^ (3 * cS + 3))⁻¹ := by positivity
    rw [hsplit]
    nlinarith
  · calc 2 * ((N:ℝ) * (T ^ ch + 2)) ≤ 2 * (9 * T ^ (ch + 1)) := by gcongr
      _ = 18 * T ^ (ch + 1) := by ring
      _ ≤ (β * T) * (β * T) ^ (ch + 1) := mul_le_mul (by linarith) (hTPowLeBetaTPow _) (by positivity) (by positivity)
      _ = (β * T) ^ (ch + 2) := by ring
      _ ≤ (β * T) ^ (2 * ch + 3 * cS + 40) := pow_le_pow_right₀ hx1 (by omega)
  · exact hQ.trans (pow_le_pow_right₀ hx1 (by omega))


end ZeroEstimates.WideScaleEstimates
