/- Reading edition
Finds a power of two between X and 2X for X ≥ 1, and proves that admissible scale data
with bounded weight profiles admit a frame with suitable dyadic moduli.
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.B.BoundedStepLogarithmicBands

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterSetup

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem exists_two_pow_between_self_and_double {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  classical
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : ¬ X ≤ (2 : ℝ) ^ j := Nat.find_min hex (by omega)
    push_neg at hlt
    rw [pow_succ]
    linarith

theorem exists_dyadic_frame_of_admissibleDefect : ∀ c' : ℕ, ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → WeightSystem} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50), 1 ≤ x → admissibleDefect ce c c' B x bound12 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, ZetaTheory.Frame c' sc (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (MatrixExpBound.topScaleIndex η)) Θ z N (boundedStepFamily h η P) (fun α => 2 ^ e α) Ω := by
  intro c'
  refine ⟨0, fun ce _ => ⟨c', ?_⟩⟩
  intro B x bound12 Θ sc h η M z σ _ P m N e hh hη eta_le_one_div_fifty hx hs hm hP hcard he hN hN'
  have hSevenLeY : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra hNonzero
      rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
      have h1 := sc.ω.weightSum3
      rw [hNonzero, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P₀ hP₀
    exact h7.trans (sc.bounded2 P₀ hP₀).2
  have hYPos : 0 < sc.Y := by linarith
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le hYPos]
    have := Real.exp_one_lt_d9
    linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hs.scale9.hPowLeH
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogHNonneg : 0 ≤ Real.log h := Real.log_nonneg hOneLeH
  have hLogMulT : Real.log (h * sc.T) = Real.log h + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have hch : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := hs.hLogHTLeN
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hNLeNMulLogY : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  obtain ⟨k, hOneLeK, hTwoPowKLe⟩ := exists_two_pow_between_self_and_double (one_le_pow₀ hOneLeT : (1 : ℝ) ≤ sc.T ^ c')
  have hYPowLeTwoPowE : ∀ α, sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e α := by
    intro α
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [(he α).1]
  have htwo : 2 * sc.T ^ c' ≤ sc.Y ^ (3 * sc.n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have hkLeE : ∀ α, k ≤ e α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((hTwoPowKLe.trans htwo).trans (hYPowLeTwoPowE α))
  have hsplit : ∀ α, ((2 ^ e α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (e α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (hkLeE α)]
  have hβ : (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (MatrixExpBound.topScaleIndex η)).β = h := by
    simp [ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid]
  refine ⟨fun α => 2 ^ (e α - k), hcard, hN, hN', fun α => (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.bounded_step_band_properties (P α) (hP α) hh hη eta_le_one_div_fifty).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · beta_reduce
    rw [hβ]
    have hq : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ sc.Y ^ (3 * sc.n) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    push_cast
    exact hq.trans (hYPowLeTwoPowE α)
  · beta_reduce
    push_cast
    rw [Real.log_pow]
    exact (he α).2
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hOneLeK (by positivity)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hTwoPowKLe (by positivity)

end ZetaTheory.SieveParams.Sieve.ParameterSetup
