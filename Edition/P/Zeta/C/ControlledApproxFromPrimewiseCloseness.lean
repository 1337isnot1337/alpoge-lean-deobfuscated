/- Reading edition
Combines a numeric error budget below one with transfer certificates for two families to
prove a controlled approximation between them, assuming prime-level evaluations are
uniformly close for most good primes. The plain name hTCube carries two meanings here, a
cube identity in the numeric lemma and a lower bound in the main proof, so it is left
unchanged.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem error_budget_lt_one {G Λ epsLeft epsRight : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 100 ≤ Λ) (hε : epsLeft + epsRight ≤ 1 / 2) :
    epsLeft + epsRight + 1 / 8 + (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
        (1 / (16 * G ^ 6) * Λ) < 1 := by
  have hGPos : 0 < G := by linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (16 * G ^ 6) * Λ := by positivity
  have e1 : 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G)) = 16000 * G ^ 9 := by field_simp; ring
  have hSixteenThousandLeGPow : (16000 : ℝ) ≤ G ^ 21 := by
    have : (100 : ℝ) ^ 21 ≤ G ^ 21 := pow_le_pow_left₀ (by norm_num) hG 21
    norm_num at this ⊢; linarith
  have hG64Lower : (192 : ℝ) ≤ G ^ 64 := by
    have : (100 : ℝ) ^ 64 ≤ G ^ 64 := pow_le_pow_left₀ (by norm_num) hG 64
    norm_num at this ⊢; linarith
  have hnum : G ^ 30 + G ^ 30 + 16000 * G ^ 9 ≤ 3 * G ^ 30 := by
    have : 16000 * G ^ 9 ≤ G ^ 21 * G ^ 9 := mul_le_mul_of_nonneg_right hSixteenThousandLeGPow (by positivity)
    have e : G ^ 21 * G ^ 9 = G ^ 30 := by ring
    linarith
  have hGQuotientBound : (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
      (1 / (16 * G ^ 6) * Λ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden, e1]
    have h1 : 1 / 4 * (1 / (16 * G ^ 6) * Λ) = Λ / (64 * G ^ 6) := by field_simp; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 3 * G ^ 30 * (64 * G ^ 6) = 192 * G ^ 36 := by ring
    have h3 : 192 * G ^ 36 ≤ G ^ 64 * G ^ 36 := mul_le_mul_of_nonneg_right hG64Lower (by positivity)
    have h4 : G ^ 64 * G ^ 36 = G ^ 100 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 64 * G ^ 6 by positivity)]
  linarith

private theorem nine_div_G_le_neg_rpow {T G : ℝ} (hT : 1000 ≤ T) (hTLeG : T ≤ G) : 9 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hTPos : 0 < T := by linarith
  set t := T ^ (1 / 3 : ℝ) with ht
  have htPos : 0 < t := Real.rpow_pos_of_pos hTPos _
  have hTCube : T = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hneg : T ^ (-((1 / 3 : ℝ) ^ 1)) = t⁻¹ := by
    rw [pow_one, Real.rpow_neg hTPos.le]
  have hTenLeT : (10 : ℝ) ≤ t := by
    have h := Real.rpow_le_rpow (by norm_num) hT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have e : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e] at h
    exact h
  rw [hneg]
  have hGPos : 0 < G := by linarith
  calc 9 / G ≤ 9 / T := div_le_div_of_nonneg_left (by norm_num) hTPos hTLeG
    _ = 9 / t ^ 3 := by rw [hTCube]
    _ ≤ t⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ htPos]
      have hNineLeTSq : (9 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hNineLeTSq htPos.le]

theorem controlled_approx_of_primewise_close {sc : InfiniteDepthScaling} (hAdmissible : PrimePowerApproximation.isAdmissible2 sc) (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ')
    (hTauPrimeLeTau : τ' ≤ sc.τ) (hCardSigmaLe : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ y : StructuralData w (∀ α, ZMod (q α))} {approxError yApproxError : ℝ} (hXiTransfer : TransferCertificate.HasUniformPathApproximation ξ (sc.G ^ 4) (sc.G ^ 30) approxError)
    (hyR : TransferCertificate.HasUniformPathApproximation y (sc.G ^ 4) (sc.G ^ 30) yApproxError)
    {xiApprox yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {epsLeft epsRight δ₀ : ℝ}
    (hε : epsLeft + epsRight ≤ 1 / 2) (hξ : Full2.HasPrimewiseApproximation sc τ' ξ xiApprox epsLeft) (hy : Full2.HasPrimewiseApproximation sc τ' y yp epsRight)
    (hD : sc.ω.ForMostGoodPrimes (1 / 8) fun P =>
      ∀ E : SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n), Uniform2 E → dist (xiApprox P E) (yp P E) ≤ δ₀) :
    ControlledApprox ξ y (δ₀ + epsLeft + epsRight + 2 * approxError + 2 * yApproxError + PrimePowerApproximation.lowDigitSum sc 1) := by
  intro X hX
  have hG : 100 ≤ sc.G := sc.hundred_le_T.trans sc.threshold_le_half
  have hGPos : 0 < sc.G := by linarith
  have hTPos : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hτ1 : τ' ≤ 1 := by
    refine hTauPrimeLeTau.trans (le_trans sc.tauBound2 (pow_le_one₀ (div_nonneg sc.tPowInvPos.le hTPos.le) ?_))
    rw [div_le_one hTPos]
    exact sc.power_bound.trans (by rw [div_le_iff₀ hTPos]; nlinarith [sc.hundred_le_T])
  have hCombinedGoodPrimes := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (hξ X hX) (hy X hX)) hD
  have hGoodPrimesSumBound : sc.ω.ForMostGoodPrimes (epsLeft + epsRight + 1 / 8) fun P =>
      dist (w.A.restrictValue P (ξ.Y X)) (w.A.restrictValue P (y.Y X)) ≤ δ₀ + epsLeft + epsRight := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hCombinedGoodPrimes le_rfl fun P hP h => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.bounded2 P hP).2 _
    have hTenPPowNLeTauQ : ∀ α, 10 * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ τ' * q α := fun α => by
      push_cast; linarith [hq α]
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h0 : τ' * q α ≤ q α := mul_le_of_le_one_left (Nat.cast_nonneg _) hτ1
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ q α := by
        have := hTenPPowNLeTauQ α
        have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    obtain ⟨E, hEUniform, hEProbLe⟩ := exists_reduction_close (X := fun α o => X o α) hX hm
    have hpr : ∀ α, prob (fun o => (fun o α => E α o) o α ≠
        project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ' := fun α => by
      refine (hEProbLe α).trans ?_
      have hQAlphaPos : (0 : ℝ) < q α := by
        have := (NeZero.ne (q α)); positivity
      rw [div_le_iff₀ hQAlphaPos]
      have := hTenPPowNLeTauQ α
      have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have d1 := h1 (fun o α => E α o) hEUniform hpr
    have d2 := h2 (fun o α => E α o) hEUniform hpr
    have d3 := h3 (fun o α => E α o) hEUniform
    have hShiftDistLeDelta : dist ((w.core P).shiftIncrement (xiApprox P fun o α => E α o)) ((w.core P).shiftIncrement (yp P fun o α => E α o)) ≤ δ₀ := by
      rw [(w.core P).isometry_pushforward.dist_eq]; exact d3
    have t := dist_triangle4 (w.A.restrictValue P (ξ.Y X)) ((w.core P).shiftIncrement (xiApprox P fun o α => E α o))
      ((w.core P).shiftIncrement (yp P fun o α => E α o)) (w.A.restrictValue P (y.Y X))
    rw [dist_comm ((w.core P).shiftIncrement (yp P fun o α => E α o))] at t
    linarith
  have hS : sc.G ^ 4 + 2 * (1 / sc.G) ≤ 2 * sc.G ^ 4 := by
    have h1 : 1 / sc.G ≤ 1 := by rw [div_le_one hGPos]; linarith
    have h2 : (2 : ℝ) ≤ sc.G ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hG 4]
    linarith
  have key := w.dist_le_of_reductions_close (δ := 1 / sc.G) (S := 2 * sc.G ^ 4) (K := 1 / (16 * sc.G ^ 6))
    (hXiTransfer X hX) (hyR X hX) (by positivity) hS hS (by positivity) sc.ω hGoodPrimesSumBound (error_budget_lt_one hG hΛ hε)
  have hsq : Real.sqrt (8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6))) = 1 / sc.G := by
    rw [show 8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6)) = (1 / sc.G) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hTCube : (1000 : ℝ) ≤ sc.T := le_trans ((by norm_num : (1000 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hAdmissible.1
  have hTCubeComparison := nine_div_G_le_neg_rpow hTCube sc.threshold_le_half
  have e : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hsq] at key
  rw [e]
  have hNineDivGEqMulInv : 9 / sc.G = 9 * (1 / sc.G) := by ring
  linarith

end ZetaTheory.GradedFlag.Approximation15
