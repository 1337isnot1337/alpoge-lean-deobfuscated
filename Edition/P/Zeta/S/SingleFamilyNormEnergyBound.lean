/- Reading edition
Shows that for sufficiently large constants the squared norm of a single transfer family
output is bounded by its diagonal profile energy plus an inverse power of T.
-/

module
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShearBlockAnalysis

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem hundred_mul_error_mul_le_inv_pow {T e : ℝ} {c c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ c)⁻¹)
    (hc : c₁ + 2 ≤ c) : 100 * e * T ≤ (T ^ c₁)⁻¹ := by
  have hTPos : 0 < T := by linarith
  have hOneLeT : 1 ≤ T := by linarith
  have hc' : T ^ c₁ * T ^ 2 ≤ T ^ c := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hOneLeT (by omega)
  have hpc : 0 < T ^ c := by positivity
  have hpc₁ : 0 < T ^ c₁ := by positivity
  have h1 : 100 * e * T ≤ T ^ 2 * (T ^ c)⁻¹ := by
    have hHundredTLeSq : 100 * T ≤ T ^ 2 := by nlinarith
    have hinv : 0 ≤ (T ^ c)⁻¹ := by positivity
    calc 100 * e * T = (100 * T) * e := by ring
      _ ≤ T ^ 2 * (T ^ c)⁻¹ := mul_le_mul hHundredTLeSq he he0 (by positivity)
  have h2 : T ^ 2 * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpc, ← div_eq_inv_mul, le_div_iff₀ hpc₁]
    linarith
  linarith

theorem norm_sq_le_diagonal_energy_add (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    ∀ {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) (X : SampleDomain → ZMod q), Uniform2 X →
      norm2 (J.Y X) ^ 2 ≤ crossEnergy sc.n a a + (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 2, fun c hc w sc g hR q _ a J X hX => ?_⟩
  have h := J.normSq_sub_crossEnergy_le w hX
  have hAbsBound := hundred_mul_error_mul_le_inv_pow sc.hundred_le_T sc.tPowInvPos.le hR.1.1 hc
  have h' := (abs_le.mp h).2
  linarith

end ZetaTheory.ShearBlockAnalysis
