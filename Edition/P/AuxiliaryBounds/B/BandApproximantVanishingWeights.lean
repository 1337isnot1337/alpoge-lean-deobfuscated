/- Reading edition
Assuming band approximants exist, finds an exponent c such that band-constant decreasing
profiles bounded by one admit vanishing weight data under wide scale parameter conditions,
with exponent monotonicity of those conditions.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
public import P.AuxiliaryBounds.M.MonotonicityOfEncodingAndApproximants

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem GridSizeBounds.antitone_exponent {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {T' : ℝ} (hW : GridSizeBounds c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : GridSizeBounds c' sc g T' := by
  obtain ⟨h1, h2, h3, h4, h5, hWSixth, h7, hWLast⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have hOneLeBetaT13 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ hOneLeBetaT13 hc
  refine ⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, hWSixth, fun P hP => ?_, hWLast⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  gcongr

theorem exists_exponent_vanishing_weights2 (h : BandApproximantExists) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → GridSizeBounds c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.VanishingWeights sc q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w sc g T' hT hEOverT hW hG hτ hInvBetaLeTau a q _ ha hOn hle hHeightBound hq
  have hHundredLeT : 100 ≤ T' := sc.hundred_le_T.trans hT
  have hOneLeT : 1 ≤ T' := by linarith
  have hTPos : 0 < T' := by linarith
  obtain ⟨hK, hKEta, hTPowLeBeta, hlo, hΛ, -, -, -⟩ := id hW
  have hOneLtBeta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le hTPowLeBeta
  have hOneLeBetaT13 : 1 < g.β * T' := by nlinarith
  have hBetaTPos : 0 < g.β * T' := by linarith
  have hPowMono : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ hOneLeBetaT13.le (by omega)
  have hTPowMono : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ hOneLeT (by omega)
  have hTPowLeBetaT : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLtBeta.le) _
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.bounded2 P hP).2
  have hRatioPowLe : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLtBeta.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ hOneLeBetaT13.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2.trans hT, hundred_le_T := hHundredLeT,
      threshold_le_half := le_rfl, tPowInvPos := inv_pos.2 hTPos, power_bound := (one_div T').ge, eps_pos := by positivity,
      tLe := le_rfl, card_le2 := hRatioPowLe }
  have hW' : GridSizeBounds cH sc' g sc'.T := (GridSizeBounds.antitone_exponent hW hOneLeT (by omega) : GridSizeBounds cH sc g T')
  have hYPowLeQ : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left hPowMono (pow_nonneg hY _)).trans hHeightBound
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := hq.trans (Real.exp_le_exp.2 hT)
  obtain ⟨J⟩ := hH w sc' g hW' a q ha hOn hle hYPowLeQ hq'
  have hR : T' ^ cH ≤ sc.G := hTPowMono.trans (hTPowLeBetaT.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hOneLtBeta.le (by omega)) (hTPowMono) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  obtain ⟨J', -⟩ := Setup2.RationalApproximantFamily.mono w J hR hB he hτ' he
  refine ⟨{ toRationalApproximantFamily := J', toBoundedStep := ha, le_one := hle, supp := ?_, hat := ?_, q_le := ?_ }⟩
  · intro m μ hμ
    obtain ⟨i, hi, hMuMem⟩ : ∃ i < g.K, μ ∈ g.windowBand i := by
      by_contra hNonzero
      push Not at hNonzero
      exact hμ (hOn.2 m μ hNonzero)
    obtain ⟨hMuLeft, hMuRight⟩ := hMuMem
    have hη := g.eta_pos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMuRight
      _ ≤ g.β * T' := by gcongr; exact e2.trans hKEta
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ hOneLeBetaT13 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ hOneLeBetaT13.le (by omega)
    have hBetaPos : 0 < g.β := by linarith
    have hTenBetaLe : 10 * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      have hTenLeTSq : (10 : ℝ) ≤ T' * T' := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (T' * T') := mul_le_mul_of_nonneg_left hTenLeTSq hBetaPos.le
        _ ≤ (g.β * g.β) * (T' * T') :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hBetaPos.le hOneLtBeta.le) (by positivity)
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul hInvBetaLeTau hHeightBound (by positivity) sc.eps_pos.le
  · have hQPos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    exact (Real.log_le_iff_le_exp hQPos).2 hq

end ZeroEstimates
