/- Reading edition
Defines scale variants with halved or quartered τ and a replaced error parameter, and
shows the hypothesis bundles and vanishing-weight witnesses transfer under depth
truncation and these rescalings.
-/

module

public import P.Zeta.S.ScaleParameterHypotheses
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PrimePowerModApproxLift
public import P.ZeroEstimates.C.CATZeroMidpointAndLayeredSumDistance
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory.PrimeCoordinates

def _root_.ZeroEstimates.InfiniteDepthScaling.halveTau (sc : InfiniteDepthScaling) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := sc.e
  τ := sc.τ / 2
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2
  hundred_le_T := sc.hundred_le_T
  threshold_le_half := sc.threshold_le_half
  tPowInvPos := sc.tPowInvPos
  power_bound := sc.power_bound
  tauPos := by have := sc.tauPos; positivity
  tauBound2 := by have := sc.tauPos; have := sc.tauBound2; linarith
  lambdaLe := sc.lambdaLe

def _root_.ZeroEstimates.InfiniteDepthScaling.quarterTau (sc : InfiniteDepthScaling) : InfiniteDepthScaling := sc.halveTau.halveTau

theorem WeakScaleHypotheses.step_valid {c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hs : WeakScaleHypotheses c B x sc h) (g : ExtendedGridPoint)
    (hβ : g.β = h) (hK : (g.K : ℝ) ≤ sc.T) (hExpLe23 : Real.exp (g.K * g.η) ≤ sc.T) (m : ℕ) (h1 : 1 ≤ m)
    (hm : m ≤ sc.n) : ScaleConditions2 c (sc.truncateDepth m h1 hm) g := by
  subst hβ
  exact ⟨⟨hs.power_bound, hs.hLowScale⟩, hK, hExpLe23, hs.hPowLeH, hs.lamLower, hs.lambdaLe, hs.lowerBound4, hs.thin, hs.tauLe⟩

theorem _root_.ZeroEstimates.Setup2.VanishingWeights.exists_weights_truncate_quarter (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) (m : ℕ) (h1 : 1 ≤ m) (hm : m < sc.n) (ha : IsDecreasingProfile m a) (hY : 4 ≤ sc.Y) :
    ∃ J' : w.VanishingWeights (sc.truncateDepth m h1 hm.le).quarterTau q a, J'.Y = J.Y := by
  have hτ := sc.tauPos
  have hYNonneg : (0 : ℝ) ≤ sc.Y := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hMeasurable2 : 10 * sc.Y ^ sc.n ≤ sc.τ * q := J.hat
  have hFourYPowLe : 4 * sc.Y ^ m ≤ sc.Y ^ sc.n := by
    obtain ⟨d, hd⟩ : ∃ d, sc.n = m + 1 + d := ⟨sc.n - m - 1, by omega⟩
    rw [hd, pow_add, pow_succ]
    have h1 : 1 ≤ sc.Y ^ d := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ sc.Y ^ m := pow_nonneg hYNonneg m
    have h3 : 4 * sc.Y ^ m ≤ sc.Y ^ m * sc.Y := by nlinarith
    have h4 : sc.Y ^ m * sc.Y ≤ sc.Y ^ m * sc.Y * sc.Y ^ d := le_mul_of_one_le_right (mul_nonneg h2 hYNonneg) h1
    linarith
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩, ha, J.le_one, J.supp, ?_,
    J.qCondition⟩, rfl⟩
  · have h := J.names X hX
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
    obtain ⟨E', hEPrimeApprox, hEPrimeRelation⟩ := ZetaTheory.ModApproxLifting.exists_prime_pow_mod_approx_lift hX P hm.le hE
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hPPowLeYPow : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
    have hTotalErrorLeTau : 2 * (sc.τ / 2 / 2) + 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
      have h3 : 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 3 * sc.τ / 10 := by
        rw [div_le_iff₀ hq]
        nlinarith
      linarith
    have hEPrimeTau : IsApproximateReduction sc.τ E' (lift2 X) := hEPrimeApprox.mono hTotalErrorLeTau
    have hd := hQ E' hEPrimeTau
    have hcone : w.cone2 P sc.n a E' = w.cone2 P m a E := by
      unfold Setup2.cone2
      split_ifs with h7
      · rw [(Cone.layered_digit_sum_truncate (w.sys P h7) ha hm.le hEPrimeTau.exists_uniform_multiplier_of_lifts).2]
        rw [show (reduce2 (P : ℕ) m ∘ E') = E from funext hEPrimeRelation]
      · rfl
    rw [hcone] at hd
    exact hd
  · show 10 * sc.Y ^ m ≤ sc.τ / 2 / 2 * q
    nlinarith

theorem _root_.ZeroEstimates.Setup2.VanishingWeights.exists_weights_halve_of_truncate (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (J : w.VanishingWeights (sc.truncateDepth m h1 hm) q a) (ha : IsDecreasingProfile m a)
    (hMeasurable2 : 10 * sc.Y ^ sc.n ≤ sc.τ / 2 * q) : ∃ J' : w.VanishingWeights sc.halveTau q a, J'.Y = J.Y := by
  have hτ := sc.tauPos
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩,
    Cone.StageBounds.is_decreasing_profile_mono9 ha hm, J.le_one, J.supp, hMeasurable2, J.qCondition⟩, rfl⟩
  have h := J.names X hX
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
  have hMappedETau : IsApproximateReduction sc.τ (fun ω => reduce2 (P : ℕ) m (E ω)) (lift2 X) := by
    refine ⟨RowInterpolation.nondegenerate_reduce hm hE.exists_uniform_multiplier_of_lifts, le_trans (FiniteProbability.prob_mono ?_) (le_trans hE.2 (by show sc.τ / 2 ≤ sc.τ; linarith))⟩
    intro ω hNe heq
    apply hNe
    simp only [project2] at heq ⊢
    rw [heq]
    exact reduce_intCast hm _
  have hd := hQ _ hMappedETau
  have hcone : w.cone2 P sc.n a E = w.cone2 P m a (fun ω => reduce2 (P : ℕ) m (E ω)) := by
    unfold Setup2.cone2
    split_ifs with h7
    · rw [(Cone.layered_digit_sum_truncate (w.sys P h7) ha hm hE.exists_uniform_multiplier_of_lifts).2]
      rfl
    · rfl
  show dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) ≤ sc.e
  rw [hcone]
  exact hd


theorem FinitePlace2.chain_of_normal {c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h h' : ℝ} (hs : FinitePlace2 (c + 1) B x sc h) (hx : 1 ≤ x)
    (hHLe2 : h / 3 ≤ h') (hHLe9 : h' ≤ h) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) :
    WeakScaleHypotheses c B x (sc.truncateDepth m h1 hm).quarterTau h' := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPowLeSucc : sc.T ^ c ≤ sc.T ^ (c + 1) := pow_le_pow_right₀ hOneLeT5 (Nat.le_succ c)
  have hTPowPos : 0 < sc.T ^ c := by positivity
  have hh : sc.T ^ (c + 1) ≤ h := hs.hPowLeH
  have hOneLePow8 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ hOneLeT5
  have hhPos : 0 < h := by linarith
  have hPrimePos2 : 0 < h' := by linarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) hOneLeT5
  have hmono : (h' * sc.T) ^ c ≤ (h * sc.T) ^ (c + 1) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hHLe9 (by linarith)) c).trans
      (pow_le_pow_right₀ hOneLeHT (Nat.le_succ c))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x ^ c ≤ sc.T
    exact (pow_le_pow_right₀ hx (Nat.le_succ c)).trans hs.hundred_le_T
  · show m ≤ ⌈x⌉₊
    exact hm.trans hs.n_eq.le
  · show sc.e ≤ (sc.T ^ c)⁻¹
    exact hs.power_bound.trans (inv_anti₀ hTPowPos hTPowLeSucc)
  · show h'⁻¹ ≤ sc.τ / 2 / 2
    have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) hHLe2
    have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
    have h5 : 0 < h⁻¹ := inv_pos.mpr hhPos
    have h6 := hs.hTauBound4
    have h7 : 100 * h⁻¹ ≤ 100 * sc.T * h⁻¹ := by nlinarith
    linarith
  · show sc.T ^ c ≤ h'
    have h7 : sc.T ^ (c + 1) = sc.T ^ c * sc.T := pow_succ _ _
    nlinarith
  · show (h' * sc.T) ^ c ≤ sc.lo
    exact hmono.trans hs.lamLower
  · show (h' * sc.T) ^ c ≤ sc.ω.Λ
    exact hmono.trans hs.lambdaLe
  · exact hs.lowerBound4
  · show sc.ω.InDyadicRange ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
    intro P hP
    obtain ⟨ha, hb⟩ := hs.thin P hP
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
    linarith [inv_anti₀ hTPowPos hTPowLeSucc]
  · exact hs.tauLe
  · exact hs.hLogBound18
  · show (h' * sc.T) ^ c ≤ sc.G
    exact hmono.trans hs.scaleCondition
  · show sc.G ^ c ≤ sc.ω.Λ
    have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.threshold_le_half]
    exact (pow_le_pow_right₀ hG (Nat.le_succ c)).trans hs.lambdaLower


theorem FinitePlace2.scale_div_le_quarter_tau {c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h h' : ℝ} (hs : FinitePlace2 (c + 1) B x sc h)
    (hHLe2 : h / 3 ≤ h') : sc.T * h'⁻¹ ≤ sc.τ / 2 / 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLePow8 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ hOneLeT5
  have hhPos : 0 < h := by linarith [hs.hPowLeH]
  have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) hHLe2
  have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
  have h5 : 0 < h⁻¹ := inv_pos.mpr hhPos
  have h6 := hs.hTauBound4
  have hTInvHPrimeLe : sc.T * h'⁻¹ ≤ sc.T * (3 * h⁻¹) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

def _root_.ZeroEstimates.InfiniteDepthScaling.withError (sc : InfiniteDepthScaling) (e' : ℝ) (h0 : 0 < e') (h1 : e' ≤ 1 / sc.T)
    (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := e'
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2
  hundred_le_T := sc.hundred_le_T
  threshold_le_half := sc.threshold_le_half
  tPowInvPos := h0
  power_bound := h1
  tauPos := sc.tauPos
  tauBound2 := h2
  lambdaLe := h3

theorem FinitePlace2.withError {c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hs : FinitePlace2 c B x sc h) (e' : ℝ) (h0 : 0 < e')
    (h1 : e' ≤ 1 / sc.T) (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ)
    (he : e' ≤ (sc.T ^ c)⁻¹) : FinitePlace2 c B x (sc.withError e' h0 h1 h2 h3) h :=
  ⟨hs.hundred_le_T, hs.n_eq, he, hs.hLowScale, hs.hTauBound4, hs.hPowLeH, hs.lamLower, hs.lambdaLe, hs.lowerBound4, hs.thin, hs.tauLe,
    hs.hLogBound18, hs.scaleCondition, hs.lambdaLower⟩

end ZetaTheory
