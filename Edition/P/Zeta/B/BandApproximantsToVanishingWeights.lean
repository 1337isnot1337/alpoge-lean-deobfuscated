/- Reading edition
Derives existence of vanishing weights for bounded decreasing bandwise constant profiles
from band approximant existence under suitable scale and modulus bounds.
-/

module

public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem vanishing_weights_of_band_approximants (hH : BandApproximantExists) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), GridParameters cF sc g sc.T →
      (g.β * sc.T) ^ cF ≤ sc.G → sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n b → g.IsBandConstant b → (∀ m μ, b m μ ≤ 1) →
        sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q → Real.log q ≤ sc.T → Nonempty (w.VanishingWeights sc q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w sc g hW hG he hInvBetaLeTau b q _ hb hOn hle hHeightBound hLogQBound
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTPos : 0 < sc.T := by linarith
  obtain ⟨-, hKEta, hTPowLeBeta, hlo, -, -, -, -⟩ := id hW
  have hOneLtBeta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le hTPowLeBeta
  have hOneLtBetaT : 1 < g.β * sc.T := by nlinarith
  have hBetaTPos : 0 < g.β * sc.T := by linarith
  have hBetaTPowLeHigher : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ hOneLtBetaT.le (by omega)
  have hTPowLeHigher : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ hOneLeT (by omega)
  have hTPowLeBetaTPow : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLtBeta.le) _
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.bounded2 P hP).2
  have hW' : GridParameters cH sc g sc.T := GridParameters.antitone_exponent2 hW hOneLeT (by omega)
  have hYPowMulLeQ : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left hBetaTPowLeHigher (pow_nonneg hY _)).trans hHeightBound
  have hQPos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp hQPos).1 hLogQBound
  obtain ⟨J⟩ := hS w sc g hW' b q hb hOn hle hYPowMulLeQ hq'
  have hR : sc.T ^ cH ≤ sc.G := hTPowLeHigher.trans (hTPowLeBetaTPow.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hOneLtBeta.le (by omega)) hTPowLeHigher (by positivity) (by positivity)
  have hInvTPowLeE : (sc.T ^ a)⁻¹ ≤ sc.e := he.ge
  have hτ : sc.τ ≤ (sc.T ^ (4 * a + 4))⁻¹ := by
    have h1 := sc.tauBound2
    rw [he] at h1
    have h2 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      congr 2
      ring
    rwa [h2] at h1
  obtain ⟨J', -⟩ := Setup2.RationalApproximantFamily.mono w J hR hB hInvTPowLeE hτ hInvTPowLeE
  refine ⟨{ toRationalApproximantFamily := J', toBoundedStep := hb, le_one := hle, supp := ?_, hat := ?_, qCondition := hLogQBound }⟩
  · intro m μ hμ
    obtain ⟨i, hi, hMuMem⟩ : ∃ i < g.K, μ ∈ g.schemeTensor i := by
      by_contra hNonzero
      push_neg at hNonzero
      exact hμ (hOn.2 m μ hNonzero)
    obtain ⟨hMuLeft, hMuRight⟩ := hMuMem
    have hη := g.etaPos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMuRight
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans hKEta
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ hOneLtBetaT (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ hOneLtBetaT.le (by omega)
    have hBetaPos : 0 < g.β := by linarith
    have hTenBetaLePow : 10 * g.β ≤ (g.β * sc.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      have hTenLeTSq : (10 : ℝ) ≤ sc.T * sc.T := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (sc.T * sc.T) := mul_le_mul_of_nonneg_left hTenLeTSq hBetaPos.le
        _ ≤ (g.β * g.β) * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hBetaPos.le hOneLtBeta.le) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc.T) ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul hInvBetaLeTau hHeightBound (by positivity) sc.tauPos.le

end ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation
