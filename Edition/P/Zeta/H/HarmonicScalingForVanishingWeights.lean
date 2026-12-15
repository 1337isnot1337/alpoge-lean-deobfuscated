/- Reading edition
Rescales T to a prescribed power while preserving the prime data and establishes existence
of vanishing weights for band profiles over an exponential modulus range.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.V.VanishingWeightsWithWiderScale

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.HarmonicRescaling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem mul_pow_pow_le_mul_pow {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) {m k c : ℕ} (hm : 1 ≤ m)
    (hMKLe : m * k ≤ c) : (b * u ^ m) ^ k ≤ (b * u) ^ c := by
  have hbu : 1 ≤ b * u := one_le_mul_of_one_le_of_one_le hb hu
  have hk : k ≤ m * k := by nlinarith
  calc (b * u ^ m) ^ k = b ^ k * u ^ (m * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ b ^ (m * k) * u ^ (m * k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) (by positivity)
    _ = (b * u) ^ (m * k) := by rw [mul_pow]
    _ ≤ (b * u) ^ c := pow_le_pow_right₀ hbu hMKLe

theorem has_uniform_box_bound_mono {ω : PrimeWeights2} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.InDyadicRange Y ζ) (hζ : ζ ≤ ζ') : ω.InDyadicRange Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem lo_le_Y (sc : InfiniteDepthScaling) : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (sc.bounded2 P hP).1.trans (sc.bounded2 P hP).2

theorem le_exp_half_of_sq_le_exp {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ Real.exp T) : x ≤ Real.exp (T / 2) := by
  have h2 : Real.exp T = Real.exp (T / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h
  exact (pow_le_pow_iff_left₀ hx (Real.exp_pos _).le (by norm_num)).mp h

theorem exists_rescaling_vanishing_weights (hS : BandApproximantExists) (cF N : ℕ) (hcF : 1 ≤ cF) (hN : 2 ≤ N) : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∃ sc' : InfiniteDepthScaling, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ N ∧
      sc'.e = (sc'.T ^ cF)⁻¹ ∧ sc.e ≤ sc'.e ∧ sc'.G = sc.G ∧ sc'.τ = sc.τ ∧ ScaleConditions2 cF sc' g ∧
      sc.Y ^ sc.n * (g.β * sc'.T) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2) ∧
      4 * g.β * Real.exp (sc.T / 2) ≤ Real.exp (3 * sc.T / 2) ∧
      ∀ (a : ℕ → ℝ → ℝ≥0) (Q₂ : ℕ) [NeZero Q₂], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ j μ, a j μ ≤ 1) →
        Real.exp (3 * sc.T / 2) ≤ Q₂ → (Q₂ : ℝ) ≤ Real.exp (2 * sc.T) → Nonempty (w.VanishingWeights sc' Q₂ a) := by
  obtain ⟨cH, hH⟩ := exists_vanishing_weights_wide hS
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ N * cF := by nlinarith
  have hNM : N ≤ N * cF := by nlinarith
  have h0 : 0 ≤ N * cF * cH := Nat.zero_le _
  have hcM : N * cF ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hNLeBound : N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hSumExponentLe : N * cF + N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hFourNCFLeBound : N * (cF * 4) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hNCFCHLeBound : N * cF * cH ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hTwiceNCFCHLeBound : N * cF * (cH * 2) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hTwoLeBound : 2 ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  refine ⟨4 * (N * cF * (cH + 1)), fun w sc g hR hGAux => ?_⟩
  obtain ⟨⟨he, hInvBetaLeTau⟩, hK, hExpKEtaLeT, hTPowLeBeta, hlo, hΛ, hfl, hThin, hYAux⟩ := hR
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hScaleLeY := lo_le_Y sc
  have hBetaTPowLeY : (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) ≤ sc.Y := hlo.trans hScaleLeY
  have hOneLeY : 1 ≤ sc.Y := (one_le_pow₀ hOneLeBetaT).trans hBetaTPowLeY
  have hYPos : 0 < sc.Y := by linarith
  have hYPowLeExpT : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos hYPos _)]
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr sc.depthBound2
  have hYLeExpT : sc.Y ≤ Real.exp sc.T :=
    (le_self_pow₀ hOneLeY (by have := sc.one_le_n; omega)).trans hYPowLeExpT
  have hTLePowN : sc.T ≤ sc.T ^ N := le_self_pow₀ hOneLeT (by omega)
  have hPowNLePow : sc.T ^ N ≤ sc.T ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ hOneLeT hNLeBound
  have hTPowLeBetaTPow : sc.T ^ (4 * (N * cF * (cH + 1))) ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) :=
    pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeBeta) _
  have hPowNLeG : sc.T ^ N ≤ sc.G := hPowNLePow.trans (hTPowLeBetaTPow.trans hGAux)
  have hPowNPos : 0 < sc.T ^ N := pow_pos hTPos N
  have he0 : 0 < ((sc.T ^ N) ^ cF)⁻¹ := inv_pos.mpr (pow_pos hPowNPos cF)
  have hInvPowLe2 : ((sc.T ^ N) ^ cF)⁻¹ ≤ 1 / sc.T ^ N := by
    rw [one_div]
    exact inv_anti₀ hPowNPos (le_self_pow₀ (one_le_pow₀ hOneLeT) (by omega))
  have hee : sc.e ≤ ((sc.T ^ N) ^ cF)⁻¹ := by
    refine he.trans ?_
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hcM)
  have hEDivTLe : sc.e / sc.T ≤ ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N := by
    have h1 : ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N = (sc.T ^ (N * cF + N))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_add]
    rw [h1]
    calc sc.e / sc.T ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT
      _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
      _ ≤ (sc.T ^ (N * cF + N))⁻¹ := inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hSumExponentLe)
  have hτ' : sc.τ ≤ (((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N) ^ 4 :=
    sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le) hEDivTLe 4)
  have hScaledGPowLeLambda : (sc.G / ((sc.T ^ N) ^ cF)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half]
    refine le_trans ?_ sc.lambdaLe
    exact pow_le_pow_left₀ (div_nonneg hGNonneg he0.le) (div_le_div_of_nonneg_left hGNonneg sc.tPowInvPos hee) 20
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ N, e := ((sc.T ^ N) ^ cF)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2.trans hTLePowN,
      hundred_le_T := sc.hundred_le_T.trans hTLePowN, threshold_le_half := hPowNLeG, tPowInvPos := he0, power_bound := hInvPowLe2, tauPos := sc.tauPos,
      tauBound2 := hτ', lambdaLe := hScaledGPowLeLambda }
  have hTPowPowEq : (sc.T ^ N) ^ cF = sc.T ^ (N * cF) := (pow_mul _ _ _).symm
  have hTLeTPow : sc.T ≤ sc.T ^ (N * cF) := le_self_pow₀ hOneLeT (by omega)
  have hPowBoundOfExponent : ∀ k : ℕ, N * cF * k ≤ 4 * (N * cF * (cH + 1)) →
      sc.ω.InDyadicRange ⌊sc.lo⌋₊ ((sc.T ^ (N * cF)) ^ k)⁻¹ := by
    intro k hk
    refine has_uniform_box_bound_mono hThin (inv_anti₀ (pow_pos (pow_pos hTPos _) _) ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hOneLeT hk
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, rfl, hee, rfl, rfl, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨le_rfl, hInvBetaLeTau⟩, hK.trans hTLePowN, hExpKEtaLeT.trans hTLePowN, ?_, ?_, ?_, hfl, ?_, hYAux⟩
    · show (sc.T ^ N) ^ cF ≤ g.β
      rw [hTPowPowEq]
      exact (pow_le_pow_right₀ hOneLeT hcM).trans hTPowLeBeta
    · exact (mul_pow_pow_le_mul_pow hOneLeBeta hOneLeT hN1 hcM).trans hlo
    · exact (mul_pow_pow_le_mul_pow hOneLeBeta hOneLeT hN1 hcM).trans hΛ
    · show sc.ω.InDyadicRange ⌊sc.lo⌋₊ ((sc.T ^ N) ^ cF)⁻¹
      rw [hTPowPowEq, ← pow_one (sc.T ^ (N * cF))]
      exact hPowBoundOfExponent 1 (by rw [mul_one]; exact hcM)
  ·
    show sc.Y ^ sc.n * (g.β * sc.T ^ N) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2)
    have hx0 : 0 ≤ (g.β * sc.T ^ N) ^ cF := by positivity
    have hBetaTPowFourthLeY : ((g.β * sc.T ^ N) ^ cF) ^ 4 ≤ sc.Y := by
      rw [← pow_mul]
      exact (mul_pow_pow_le_mul_pow hOneLeBeta hOneLeT hN1 hFourNCFLeBound).trans hBetaTPowLeY
    have hxn : ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp (sc.T / 2) := by
      have h1 : (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4 ≤ Real.exp (sc.T / 2) ^ 4 := by
        calc (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4
            = (((g.β * sc.T ^ N) ^ cF) ^ 4) ^ (sc.n + 1) := by ring
          _ ≤ sc.Y ^ (sc.n + 1) := pow_le_pow_left₀ (by positivity) hBetaTPowFourthLeY _
          _ ≤ sc.Y ^ (sc.n * 2) := pow_le_pow_right₀ hOneLeY (by have := sc.one_le_n; omega)
          _ = (sc.Y ^ sc.n) ^ 2 := pow_mul _ _ _
          _ ≤ Real.exp sc.T ^ 2 := pow_le_pow_left₀ (by positivity) hYPowLeExpT 2
          _ = Real.exp (sc.T / 2) ^ 4 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp h1
    rw [pow_mul]
    calc sc.Y ^ sc.n * ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
          mul_le_mul hYPowLeExpT hxn (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
  ·
    have hBetaSqLeExpT : g.β ^ 2 ≤ Real.exp sc.T := by
      calc g.β ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hOneLeT) 2
        _ ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ hOneLeBetaT hTwoLeBound
        _ ≤ Real.exp sc.T := hBetaTPowLeY.trans hYLeExpT
    have hExpAux := le_exp_half_of_sq_le_exp (by linarith) hBetaSqLeExpT
    have h4 : (4 : ℝ) ≤ Real.exp (sc.T / 2) := by
      have := Real.add_one_le_exp (sc.T / 2); linarith [sc.hundred_le_T]
    have hExpHalfTNonneg : 0 ≤ Real.exp (sc.T / 2) := (Real.exp_pos _).le
    calc 4 * g.β * Real.exp (sc.T / 2)
        ≤ Real.exp (sc.T / 2) * Real.exp (sc.T / 2) * Real.exp (sc.T / 2) :=
          mul_le_mul (mul_le_mul h4 hExpAux (by linarith) hExpHalfTNonneg) le_rfl hExpHalfTNonneg (mul_nonneg hExpHalfTNonneg hExpHalfTNonneg)
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  ·
    intro a Q₂ _ hst hTRange hle hLogQ hQLe
    have hW : GridParameters cH sc' g (sc.T ^ (N * cF)) := by
      refine ⟨hK.trans hTLeTPow, hExpKEtaLeT.trans hTLeTPow, ?_, ?_, ?_, hfl, ?_, hYAux⟩
      · rw [← pow_mul]
        exact (pow_le_pow_right₀ hOneLeT hNCFCHLeBound).trans hTPowLeBeta
      · exact (mul_pow_pow_le_mul_pow hOneLeBeta hOneLeT hM1 hNCFCHLeBound).trans hlo
      · exact (mul_pow_pow_le_mul_pow hOneLeBeta hOneLeT hM1 hNCFCHLeBound).trans hΛ
      · exact hPowBoundOfExponent cH hNCFCHLeBound
    have hBetaScalePowLeG : (g.β * sc.T ^ (N * cF)) ^ cH ≤ sc'.G :=
      (mul_pow_pow_le_mul_pow hOneLeBeta hOneLeT hM1 hNCFCHLeBound).trans hGAux
    have hTauLeInvScalePow : sc'.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
      show sc.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹
      have hEDivTNonneg : 0 ≤ sc.e / sc.T := div_nonneg sc.tPowInvPos.le hTPos.le
      have hEDivTLeE : sc.e / sc.T ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT
      have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos]; exact hOneLeT)
      calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
        _ ≤ sc.e / sc.T := pow_le_of_le_one hEDivTNonneg (hEDivTLeE.trans he1) (by norm_num)
        _ ≤ sc.e := hEDivTLeE
        _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
        _ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
            rw [← pow_mul]
            exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hNCFCHLeBound)
    have hYPowScalePowLeQTwo : sc'.Y ^ sc'.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂ := by
      show sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂
      have hx2 : ((g.β * sc.T ^ (N * cF)) ^ cH) ^ 2 ≤ Real.exp sc.T := by
        rw [← pow_mul]
        exact (mul_pow_pow_le_mul_pow hOneLeBeta hOneLeT hM1 hTwiceNCFCHLeBound).trans (hBetaTPowLeY.trans hYLeExpT)
      have hx := le_exp_half_of_sq_le_exp (by positivity) hx2
      calc sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
            mul_le_mul hYPowLeExpT hx (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Q₂ := hLogQ
    have hQ : (Q₂ : ℝ) ≤ Real.exp sc'.T := by
      show (Q₂ : ℝ) ≤ Real.exp (sc.T ^ N)
      refine hQLe.trans (Real.exp_le_exp.mpr ?_)
      calc 2 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.hundred_le_T]
        _ ≤ sc.T ^ N := pow_le_pow_right₀ hOneLeT hN
    have hTPrimeLeTPow : sc'.T ≤ sc.T ^ (N * cF) := by
      show sc.T ^ N ≤ sc.T ^ (N * cF)
      exact pow_le_pow_right₀ hOneLeT hNM
    have hinv : (sc.T ^ (N * cF))⁻¹ ≤ sc'.e := by
      show (sc.T ^ (N * cF))⁻¹ ≤ ((sc.T ^ N) ^ cF)⁻¹
      rw [hTPowPowEq]
    exact hH w sc' g (sc.T ^ (N * cF)) hTPrimeLeTPow hinv hW hBetaScalePowLeG hTauLeInvScalePow hInvBetaLeTau a Q₂ hst hTRange hle hYPowScalePowLeQTwo hQ

end ZetaTheory.SelectedCoordinatePairs.HarmonicRescaling
