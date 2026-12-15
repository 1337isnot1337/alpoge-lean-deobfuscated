/- Reading edition
Shows under the band approximant hypothesis that dyadic moduli between 2^(e+2n) and
2^(2e+2n) admit vanishing weight systems while satisfying the needed size and logarithmic
bounds.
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

theorem hundred_le_lam (hH : BandApproximantExists) : ∀ c' : ℕ, ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ}
    {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → WeightSystem} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) → z ≤ bound12 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.VanishingWeights sc Q (boundedStepFamily h η P α)) := by
  intro c'
  obtain ⟨threshold3, C₀, hs⟩ := exists_good_modulus_top_window hH
  refine ⟨threshold3, C₀, fun ce hce => ?_⟩
  obtain ⟨cs, hcs⟩ := hs ce hce
  refine ⟨max cs (max c' 2), ?_⟩
  intro B x bound12 Θ w sc h η M z σ P m e hx st hm hP hz he
  have hc1 : cs ≤ max cs (max c' 2) := le_max_left _ _
  have hCLeNestedMax : c' ≤ max cs (max c' 2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 2 ≤ max cs (max c' 2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have sup := (hcs (w := w) (U := sc.T / 4) hx (admissibleDefect.mono hx hc1 le_rfl le_rfl st) hm le_rfl).1
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hXSqLeT : x ^ 2 ≤ sc.T := (pow_le_pow_right₀ hx hc3).trans st.scale9.hundred_le_T
  have hXLeTDivTen : x ≤ sc.T / 10 := by
    by_contra H
    push_neg at H
    have h1 : sc.T / 10 * (sc.T / 10) < x * x := mul_lt_mul'' H H (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ sc.T by linarith)]
  have hn : (sc.n : ℝ) ≤ sc.T / 10 + 1 := by
    have h1 : (sc.n : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast st.scale9.scaled_linear_term_le_fourth_pow
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := st.step.ge
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans st.step.pow_le
  have hΘ : Θ ≤ sc.T / 100 := by
    nlinarith [mul_le_mul_of_nonneg_right hHundredLeTheta (show (0 : ℝ) ≤ Θ by linarith)]
  have hLeTDivHundred : bound12 ≤ sc.T / 100 := st.hScaleBoundLeTheta.trans hΘ
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoUpper := Real.log_two_lt_d9
  have hLogTwoNonneg : (0 : ℝ) ≤ Real.log 2 := by linarith
  have hnl : (sc.n : ℝ) * Real.log 2 ≤ (sc.T / 10 + 1) * 0.6931471808 :=
    mul_le_mul hn hLogTwoUpper.le hLogTwoNonneg (by linarith)
  have hNLogTwoNonneg : (0 : ℝ) ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogTwoNonneg
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans st.scale9.hPowLeH
  have hHTPos : 0 < h * sc.T := mul_pos (by linarith) (by linarith)
  have hLogHTNonneg : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hCLogHTLeN : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c' : ℝ) ≤ ((max cs (max c' 2) : ℕ) : ℝ) := by exact_mod_cast hCLeNestedMax
    nlinarith [st.hLogHTLeN]
  have hLogTwoPow : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  refine ⟨fun α => ?_, fun α => ?_, ?_⟩
  · have hp : (h * sc.T) ^ c' ≤ (2 : ℝ) ^ (2 * sc.n) := by
      rw [← Real.log_le_log_iff (pow_pos hHTPos _) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith)
        (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)]
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  · obtain ⟨h1, h2⟩ := he α
    rw [hLogTwoPow]
    push_cast
    nlinarith
  · intro α Q _ hAlphaCondition hQCondition
    obtain ⟨h1, h2⟩ := he α
    have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hlo : Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast hAlphaCondition)
    have hhi : Real.log Q ≤ Real.log ((2 ^ (e α + 2 * sc.n + e α) : ℕ) : ℝ) :=
      Real.log_le_log hQPos (by rw [pow_add]; exact_mod_cast hQCondition)
    rw [hLogTwoPow] at hlo hhi
    push_cast at hlo hhi
    exact (sup (P α) (hP α)).1 Q (by nlinarith) (by nlinarith)

end ZetaTheory.SieveParams.Sieve.ParameterSetup
