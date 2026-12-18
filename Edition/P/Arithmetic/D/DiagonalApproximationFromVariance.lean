/- Reading edition
Proves DiagonalApproximation from PrimeParameterBounds, ScaleBounds, and
VarianceDistanceBound via iterated_prepend_zero, rescaling, and bounded-radius approximation.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFramework
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts
import P.Auxiliary.C.ConeGenerationAndReduction

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scales (ScaleConfig scaleParam etaOfScale invScaleParamPow)

private theorem iterated_prepend_zero {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l : ℝ}
    (L : OrderedLevels D η l) (j : ℕ) : iteratedPrependLevel L 0 j = L.G j := by
  cases j <;> rfl

private theorem dyadic_scale_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ windowLogWidth η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem approximation_on_diagonal (hPrimeBounds : PrimeParameterBounds) (hScaleBounds : ScaleBounds) (hVarianceDistance : VarianceDistanceBound) :
    DiagonalApproximation := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V hVMem hV
  have hs : ArithmeticCore.Scales.ScaleBounds3 s := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_scale_bounds s adm.ok
  obtain ⟨hScaleGeOne, hScaleStep, -, unit, hScaleRatio, hScaleTail, -, -⟩ := hScaleBounds adm
  obtain ⟨y, eqv, hRound, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have hJ := hs.J
  have hLambdaCoe := hs.lambdaNNReal
  have hbase : 1 ≤ s.baseSizeBound n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V hVMem fun ω => (hV ω).trans (by
    exact_mod_cast ImportedChain.budget_mono2 hbase (by unfold ex; omega))
  have hWGeOne : (1 : ℝ) ≤ widthDenominator n a s := by exact_mod_cast hScaleGeOne
  have hΘ : 1 ≤ levelErrorFactor a s := by linarith
  have hε0 : 0 < firstErrorBound n a s := hs.errorBound_pos _
  have hinv : (scaleParam s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hErrLeOne : firstErrorBound n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : firstErrorBound n a s ≤ √(scaleParam s * firstErrorBound n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hPowLe : levelErrorFactor a s ^ j ≤ levelErrorFactor a s ^ n := pow_le_pow_right₀ hΘ hj
  have hPowSqrtNonneg : 0 ≤ levelErrorFactor a s ^ j * √(scaleParam s * firstErrorBound n a s) := by positivity
  have hPowSqrtLe : levelErrorFactor a s ^ j * √(scaleParam s * firstErrorBound n a s) * levelErrorFactor a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right hPowLe (Real.sqrt_nonneg (scaleParam s * firstErrorBound n a s))
    nlinarith
  have hInvPos : 0 < invScaleParamPow s a := hs.errorBound_pos a
  have hEBound : invScaleParamPow s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hMulInv : scaleParam s ^ a * invScaleParamPow s a = 1 := by
    rw [ArithmeticCore.Scales.invScaleParamPow, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : levelErrorFactor a s * invScaleParamPow s a ^ 2 = scaleParam s ^ 2 := by
    calc levelErrorFactor a s * invScaleParamPow s a ^ 2 = scaleParam s ^ 2 * (scaleParam s ^ a * invScaleParamPow s a) ^ 2 := by rw [levelErrorFactor]; ring
      _ = scaleParam s ^ 2 := by rw [hMulInv]; ring
  have hXE : levelErrorFactor a s ^ j * √(scaleParam s * firstErrorBound n a s) * 10000 ≤ invScaleParamPow s a ^ 2 := by
    have : levelErrorFactor a s ^ j * √(scaleParam s * firstErrorBound n a s) * scaleParam s ^ 2 ≤ invScaleParamPow s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have hErrLeSqrt : levelErrorFactor a s ^ j * firstErrorBound n a s ≤ levelErrorFactor a s ^ j * √(scaleParam s * firstErrorBound n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hALe : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have hHundredLe : 100 ≤ invScaleParamPow s a * s.lam := by
    have := adm.ok.pow_le_lam hALe
    rw [pow_succ] at this
    nlinarith
  have hPowLeLam : levelErrorFactor a s ^ j ≤ s.lam := by
    rw [levelErrorFactor, ← pow_mul]
    refine adm.ok.pow_le_lam ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : PrimeInDyadicInterval 10 s.J, (ApproxLe (levelErrorFactor a s ^ j * √(scaleParam s * firstErrorBound n a s) * s.lam) (fun E => s.lambdaNNReal • (T.low p).G j E) (y p) ∧
      (ApproxLe (levelErrorFactor a s ^ j * √(scaleParam s * firstErrorBound n a s) * s.lam) (y p) fun E => s.lambdaNNReal • iteratedPrependLevel (T.high p) (j - j) j E) ∧
      ∀ E, Uniform2 E → norm2 (fixedProj (y p E)) ≤ 2 * (levelErrorFactor a s ^ j * firstErrorBound n a s * s.lam)) →
      ∀ E, Uniform2 E → dist (y p E) (s.lambdaNNReal • (T.low p).G j E) ≤ 3 / 5 * invScaleParamPow s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, iterated_prepend_zero] at up
    have hEtaNonneg : 0 ≤ etaOfScale s := by unfold etaOfScale; positivity
    have hEtaLeOne : etaOfScale s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have hTwoDivLe : (2 : ℝ) / widthDenominator n a s ≤ 2 := div_le_self (by norm_num) hWGeOne
    have hNonneg : 0 ≤ windowLogWidth (enlargedWidth n a s) :=
      dyadic_scale_nonneg (add_nonneg hEtaNonneg (by positivity)) (show etaOfScale s + 2 / widthDenominator n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ scaleParam s := (ArithmeticCore.Scales.nat_succ_le_T n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hJEtaLe : (j : ℝ) * etaOfScale s ≤ 1 :=
      calc (j : ℝ) * etaOfScale s ≤ scaleParam s * (scaleParam s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hEtaNonneg
        _ = (scaleParam s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have hVarDist := hVarianceDistance (T.high p) (T.low p) (hPrimeBounds adm p).2.2.1 (hPrimeBounds adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' hNonneg).trans hScaleTail)
      ((mul_le_mul_of_nonneg_left hs.windowLogWidth_le_eta (Nat.cast_nonneg j)).trans hJEtaLe) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (windowLogWidth (enlargedWidth n a s) - windowLogWidth (etaOfScale s)) ≤ invScaleParamPow s a ^ 2 / 4 := by
      rcases le_total 0 (windowLogWidth (enlargedWidth n a s) - windowLogWidth (etaOfScale s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans hScaleRatio
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.lambdaNNReal • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at hVarDist ⊢
    rw [hLambdaCoe] at hVarDist
    set X := levelErrorFactor a s ^ j * √(scaleParam s * firstErrorBound n a s)
    have hLamLower2 : 0 ≤ s.lam := by linarith [sq_nonneg (scaleParam s)]
    have hν : X * s.lam + 2 * (levelErrorFactor a s ^ j * firstErrorBound n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right hErrLeSqrt hLamLower2]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) hInvPos.le hEBound]
    have h₂ : (X * s.lam + 2 * (levelErrorFactor a s ^ j * firstErrorBound n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (levelErrorFactor a s ^ j * firstErrorBound n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * invScaleParamPow s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 hPowSqrtNonneg]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * invScaleParamPow s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * invScaleParamPow s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (invScaleParamPow s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * invScaleParamPow s a ^ 2) := by linarith
        _ ≤ (3 / 5 * invScaleParamPow s a * s.lam) ^ 2 := by linarith [sq_nonneg (invScaleParamPow s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have hLamLower2 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < scaleParam s) (by linarith : (0 : ℝ) < scaleParam s)]
  have hLamNeZero : s.lambdaNNReal ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at hLambdaCoe; linarith
  have hApproxSum : ArithmeticCore.Scales.GoodApprox 𝒮 (9 * levelErrorFactor a s ^ j * firstErrorBound n a s + 9 * levelErrorFactor a s ^ j * firstErrorBound n a s)
      (levelErrorFactor a s ^ j * firstErrorBound n a s + 3 / 5 * invScaleParamPow s a) (s.lambdaNNReal⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine ForMostGoodPrimes.mono (ForMostGoodPrimes.conj2 lift hRound) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (RowInterpolation.nondegenerate_reduce hj hE.1)
    rw [← (𝒮 p).dist_pushforward, TowerTransport.pushforward_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := MetricCone.dist_smul_smul s.lambdaNNReal (A.reduceFiltration p.1 (s.lambdaNNReal⁻¹ • u)) ((𝒮 p).pushforward ((𝒮 p).T.G j E))
    rw [ArithmeticModel.reduce_smul, smul_smul, mul_inv_cancel₀ hLamNeZero, one_smul, hLambdaCoe, ← ArithmeticModel.reduce_smul, T.link p j] at h₃
    show dist _ ((𝒮 p).pushforward ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) hLamLower2
  have hSqLe : invScaleParamPow s a ^ 2 ≤ invScaleParamPow s a := pow_le_of_le_one hInvPos.le hEBound two_ne_zero
  have hHundredInvLe : 100 * invScaleParamPow s a ≤ 1 := hs.hundred_mul_errorBound_le_one adm.accuracy
  obtain ⟨G, hG, hG2⟩ := ArithmeticCore.Scales.eventually_scale_iff.1 (ArithmeticCore.Scales.eventually_approx_bounded_radius (n := n) hA (le_refl 10) 1
    (ArithmeticCore.Scales.with_exponent_bounds (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.G_norm_sq_and_gaussian_moments _ hj E hE).2, ArithmeticCore.Scales.eventually_scale_iff.1 (ArithmeticCore.Scales.eventually_tower_norm_le_one n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.G_equivariant _ hj).inFixedPolar E hE).firstMoment⟩) hVMem (by linarith) (by linarith) (hu.smul hA s.lambdaNNReal⁻¹) hApproxSum
  have hti : s.invLambdaPow 1 * (invScaleParamPow s a * s.lam) = invScaleParamPow s a := by
    rw [show s.invLambdaPow 1 * (invScaleParamPow s a * s.lam) = invScaleParamPow s a * (s.lam * s.invLambdaPow 1) by ring, hs.lam_mul_exceptionRate_one, mul_one]
  have hMulLe := mul_le_mul_of_nonneg_left hHundredLe (hs.exceptionRate_pos 1).le
  refine ⟨G, hG.mono le_rfl ?_, hG2.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, hLambdaCoe]
  calc s.lam⁻¹ * (3 * levelErrorFactor a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.hundred_le_lam]
    _ = s.lam ^ 256 := by ring
end ArithmeticCore.E.PreliminaryApproximation
