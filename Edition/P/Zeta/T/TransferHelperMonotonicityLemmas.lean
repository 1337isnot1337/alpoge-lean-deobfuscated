/- Reading edition
Collects auxiliary lemmas for empty-index shift bounds, within-bounds inheritance under
step decay, error monotonicity, scaling-error domination, zero-error harmonic balance
specialization, and a linear error inequality.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PeakWindowOffsetEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ScaleLemmas3

open ZeroEstimates AuxiliaryTheory ZetaTheory.TransferCertificate

theorem le_coord_shift_zero_of_is_empty {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    (ξ : StructuralData w (∀ α, ZMod (Q α))) (y : StructuralData w (∀ α, ZMod (q α))) : Le liftAdd ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => liftAdd (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

theorem within_bounds_of_le_and_step_decay {r : ℕ} {k₀ k₁ : ℤ} {ω P : WeightSystem} (hr : 1 ≤ r) (hP : P.withinBounds r k₀ k₁)
    (hs : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ P j k) :
    ω.withinBounds r k₀ k₁ := by
  obtain ⟨_, h1, h2, h3⟩ := hP
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => (hle j k).trans (h1 j k),
    fun j k hj => le_antisymm ((hle j k).trans (h2 j k hj).le) (by positivity), fun j k hjk => h3 j k ?_⟩
  · have h := hs j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have key : ((ω (j + 1) k : ℝ≥0) : ℝ) ≤ ω j k := by
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_pos (by linarith : (0 : ℝ) < r) (sub_pos.mpr hlt)]
    exact_mod_cast key
  · intro hz
    apply hjk
    exact le_antisymm (hz ▸ hle j k) (by positivity)

theorem witt_filtered_mono_error {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R o o' : ℝ} (h : HasUniformBoundedApproximation y R o)
    (ho : o ≤ o') : HasUniformBoundedApproximation y R o' := fun X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans ho⟩

theorem low_digit_sum_mono {sc : InfiniteDepthScaling} (hT : 1 ≤ sc.T) {k k' : ℕ} (hk : k ≤ k') : PrimePowerApproximation.lowDigitSum sc k ≤ PrimePowerApproximation.lowDigitSum sc k' := by
  unfold PrimePowerApproximation.lowDigitSum
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 / 3 : ℝ)) ^ k' ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem inv_t_le_low_digit_sum_seven {sc : InfiniteDepthScaling} (hT : 1 ≤ sc.T) : sc.T⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
  unfold PrimePowerApproximation.lowDigitSum
  rw [← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hT
  norm_num

theorem harmonic_balance_zero_errors {c : ℕ} {Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U radius3 US zc δ δ₁ o e Λ : ℝ}
    (hR : ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ) :
    ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 :=
  ⟨hR.env, hR.hSizeLeTheta, hR.valLeOne, hR.scaled_bound_le, hR.hInvBetaLeTheta, hR.r_le, hR.exists_good_modulus, hR.hRadiusLeLo, hR.hRadiusLe4,
    hR.hUAddLogLeUS, hR.hUSLe, hR.hULower8, hR.log_h_le_log_mul, hR.hRadiusAddLeUS, hR.card_le, hR.hLeThetaSq, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl⟩


theorem scaled_sum_estimate {s δ e1 secondErr thirdErr errBound2 κ u v scaleFactor9 hRep4 o deltaR exponent5 C1 : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (he1 : 0 ≤ e1) (hE1Le2 : e1 ≤ errBound2) (hSecondNonneg5 : 0 ≤ secondErr) (hDigitSumFive : secondErr ≤ errBound2) (hThirdNonneg : 0 ≤ thirdErr) (hExpBound10 : thirdErr ≤ errBound2)
    (hκ : κ ≤ 2 * errBound2) (hu : u ≤ errBound2) (hNz2 : 0 ≤ v) (hWitness : v ≤ errBound2) (hScaleNonneg12 : 0 ≤ scaleFactor9) (hrx : 0 ≤ hRep4) (ho : 0 ≤ o)
    (hδr : 0 ≤ deltaR) (hC1Nonneg2 : 0 ≤ C1) :
    δ * s + e1 * s + 8 * κ + secondErr + 20 * (thirdErr + C1 * (hRep4 * o + deltaR)) + u
        + 2 * ((exponent5 * errBound2 + exponent5 * scaleFactor9) * s + exponent5 * errBound2 + exponent5 * v) ≤
      (δ + (100 + 10 * |exponent5| + 20 * C1) * errBound2 + (100 + 10 * |exponent5| + 20 * C1) * scaleFactor9
        + (100 + 10 * |exponent5| + 20 * C1) * hRep4 * o + (100 + 10 * |exponent5| + 20 * C1) * deltaR - 2 * e1) * s := by
  have hs0 : 0 ≤ s := by linarith
  have hSevenNonneg : 0 ≤ errBound2 := he1.trans hE1Le2
  have hA := abs_nonneg exponent5
  have hExponentLeAbs := le_abs_self exponent5
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ x * s := fun x hx => le_mul_of_one_le_right hx hs
  have f1 : exponent5 * errBound2 * s ≤ |exponent5| * errBound2 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExponentLeAbs hSevenNonneg) hs0
  have f2 : exponent5 * scaleFactor9 * s ≤ |exponent5| * scaleFactor9 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExponentLeAbs hScaleNonneg12) hs0
  have hExponentSevenLeScaled : exponent5 * errBound2 ≤ |exponent5| * errBound2 * s :=
    (mul_le_mul_of_nonneg_right hExponentLeAbs hSevenNonneg).trans (up _ (mul_nonneg hA hSevenNonneg))
  have hExponentVLeScaled : exponent5 * v ≤ |exponent5| * errBound2 * s :=
    ((mul_le_mul_of_nonneg_right hExponentLeAbs hNz2).trans (mul_le_mul_of_nonneg_left hWitness hA)).trans (up _ (mul_nonneg hA hSevenNonneg))
  have hSevenLeScaled : errBound2 ≤ errBound2 * s := up _ hSevenNonneg
  have hCFiberOLeScaled : C1 * hRep4 * o ≤ C1 * hRep4 * o * s := up _ (mul_nonneg (mul_nonneg hC1Nonneg2 hrx) ho)
  have hCDeltaRLeScaled : C1 * deltaR ≤ C1 * deltaR * s := up _ (mul_nonneg hC1Nonneg2 hδr)
  have hEOneScaledLeSevenScaled : e1 * s ≤ errBound2 * s := mul_le_mul_of_nonneg_right hE1Le2 hs0
  have g1 : 0 ≤ C1 * errBound2 * s := mul_nonneg (mul_nonneg hC1Nonneg2 hSevenNonneg) hs0
  have g2 : 0 ≤ |exponent5| * errBound2 * s := mul_nonneg (mul_nonneg hA hSevenNonneg) hs0
  have hScaleMulSNonneg : 0 ≤ scaleFactor9 * s := mul_nonneg hScaleNonneg12 hs0
  have hAbsExpScaleMulSNonneg : 0 ≤ |exponent5| * scaleFactor9 * s := mul_nonneg (mul_nonneg hA hScaleNonneg12) hs0
  have hCScaleMulSNonneg : 0 ≤ C1 * scaleFactor9 * s := mul_nonneg (mul_nonneg hC1Nonneg2 hScaleNonneg12) hs0
  have hFiberOMulSNonneg : 0 ≤ hRep4 * o * s := mul_nonneg (mul_nonneg hrx ho) hs0
  have hAbsExpFiberOMulSNonneg : 0 ≤ |exponent5| * hRep4 * o * s := mul_nonneg (mul_nonneg (mul_nonneg hA hrx) ho) hs0
  have hDeltaRMulSNonneg : 0 ≤ deltaR * s := mul_nonneg hδr hs0
  have hAbsExpDeltaRMulSNonneg : 0 ≤ |exponent5| * deltaR * s := mul_nonneg (mul_nonneg hA hδr) hs0
  have hSevenMulSNonneg : 0 ≤ errBound2 * s := mul_nonneg hSevenNonneg hs0
  nlinarith only [f1, f2, hExponentSevenLeScaled, hExponentVLeScaled, hSevenLeScaled, hCFiberOLeScaled, hCDeltaRLeScaled, hEOneScaledLeSevenScaled, g1, g2, hScaleMulSNonneg, hAbsExpScaleMulSNonneg, hCScaleMulSNonneg, hFiberOMulSNonneg, hAbsExpFiberOMulSNonneg, hDeltaRMulSNonneg, hAbsExpDeltaRMulSNonneg, hSevenMulSNonneg, hDigitSumFive, hExpBound10, hκ, hu, hδ]

end ZetaTheory.SieveParams.ScaleLemmas3
