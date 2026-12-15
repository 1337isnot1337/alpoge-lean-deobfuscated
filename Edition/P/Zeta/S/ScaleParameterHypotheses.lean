/- Reading edition
Packages the numerical relations among x, h and scale parameters into hypothesis
structures, including a weakened depth version and a field extension, and defines depth
truncation and range replacement.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.V.VanishingLiftScaleWitnesses

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates

structure FinitePlace2 (c : ℕ) (B x : ℝ) (sc : InfiniteDepthScaling) (h : ℝ) : Prop where
  hundred_le_T : x ^ c ≤ sc.T
  n_eq : sc.n = ⌈x⌉₊
  power_bound : sc.e ≤ (sc.T ^ c)⁻¹
  hLowScale : h⁻¹ ≤ sc.τ
  hTauBound4 : 100 * sc.T * h⁻¹ ≤ sc.τ
  hPowLeH : sc.T ^ c ≤ h
  lamLower : (h * sc.T) ^ c ≤ sc.lo
  lambdaLe : (h * sc.T) ^ c ≤ sc.ω.Λ
  lowerBound4 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.InDyadicRange ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  tauLe : sc.Y ≤ 2 * sc.lo
  hLogBound18 : Real.log sc.Y ≤ B * Real.log x
  scaleCondition : (h * sc.T) ^ c ≤ sc.G
  lambdaLower : sc.G ^ c ≤ sc.ω.Λ

structure FieldScaleHypotheses {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroEstimates.Field.Quantitative2.Setup2 L)
    (c : ℕ) (B x : ℝ) (sc : InfiniteDepthScaling) (h : ℝ) : Prop extends FinitePlace2 c B x sc h where
  hActive2 : w.HasVanishingLift sc.ω ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  scale_le_S : w.supportedSet ^ 10 ≤ Real.log x


structure WeakScaleHypotheses (c : ℕ) (B x : ℝ) (sc : InfiniteDepthScaling) (h : ℝ) : Prop where
  hundred_le_T : x ^ c ≤ sc.T
  scaled_linear_term_le_fourth_pow : sc.n ≤ ⌈x⌉₊
  power_bound : sc.e ≤ (sc.T ^ c)⁻¹
  hLowScale : h⁻¹ ≤ sc.τ
  hPowLeH : sc.T ^ c ≤ h
  lamLower : (h * sc.T) ^ c ≤ sc.lo
  lambdaLe : (h * sc.T) ^ c ≤ sc.ω.Λ
  lowerBound4 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.InDyadicRange ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  tauLe : sc.Y ≤ 2 * sc.lo
  hLogBound18 : Real.log sc.Y ≤ B * Real.log x
  scaleCondition : (h * sc.T) ^ c ≤ sc.G
  lambdaLower : sc.G ^ c ≤ sc.ω.Λ

theorem FinitePlace2.toD {c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hs : FinitePlace2 c B x sc h) : WeakScaleHypotheses c B x sc h :=
  ⟨hs.hundred_le_T, hs.n_eq.le, hs.power_bound, hs.hLowScale, hs.hPowLeH, hs.lamLower, hs.lambdaLe, hs.lowerBound4, hs.thin, hs.tauLe,
    hs.hLogBound18, hs.scaleCondition, hs.lambdaLower⟩

theorem _root_.ZeroEstimates.InfiniteDepthScaling.mul_log_le_T (sc : InfiniteDepthScaling) (m : ℕ) (hm : m ≤ sc.n) : m * Real.log sc.Y ≤ sc.T := by
  rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
  · calc (m : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY
      _ ≤ sc.T := sc.depthBound2
  · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hY.le
    linarith [sc.hundred_le_T]

def _root_.ZeroEstimates.InfiniteDepthScaling.truncateDepth (sc : InfiniteDepthScaling) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) : InfiniteDepthScaling :=
  { sc with n := m, one_le_n := h1, depthBound2 := sc.mul_log_le_T m hm }

theorem _root_.ZeroEstimates.InfiniteDepthScaling.e_le_inv_of_le_T (sc : InfiniteDepthScaling) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.e ≤ 1 / T₁ :=
  sc.power_bound.trans (one_div_le_one_div_of_le (by linarith) h3)

theorem _root_.ZeroEstimates.InfiniteDepthScaling.tau_le_of_le_T (sc : InfiniteDepthScaling) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.τ ≤ (sc.e / T₁) ^ 4 := by
  have he := sc.tPowInvPos
  have hTOnePos : 0 < T₁ := by linarith
  have h : sc.e / sc.T ≤ sc.e / T₁ := div_le_div_of_nonneg_left he.le hTOnePos h3
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith [sc.hundred_le_T])
  exact sc.tauBound2.trans (pow_le_pow_left₀ h0 h 4)

def _root_.ZeroEstimates.InfiniteDepthScaling.restrictHeight (sc : InfiniteDepthScaling) (T₁ : ℝ) (h1 : sc.n * Real.log sc.Y ≤ T₁) (h2 : 100 ≤ T₁)
    (h3 : T₁ ≤ sc.T) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := T₁
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := h1
  hundred_le_T := h2
  threshold_le_half := h3.trans sc.threshold_le_half
  tPowInvPos := sc.tPowInvPos
  power_bound := ZeroEstimates.InfiniteDepthScaling.e_le_inv_of_le_T sc T₁ h2 h3
  tauPos := sc.tauPos
  tauBound2 := ZeroEstimates.InfiniteDepthScaling.tau_le_of_le_T sc T₁ h2 h3
  lambdaLe := sc.lambdaLe

end ZetaTheory
