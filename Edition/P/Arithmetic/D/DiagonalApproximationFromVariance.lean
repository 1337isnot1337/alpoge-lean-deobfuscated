/- Reading edition
Combines prime and scale bounds with a variance-based distance estimate to establish the
diagonal approximation for the preliminary construction.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFramework
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts
import P.Auxiliary.C.ConeGenerationAndReduction

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scales (logT encoding_of_combined_input etaOfScale invLogPow)

private theorem iterated_prepend_zero {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l : ℝ}
    (L : OrderedLevels D η l) (j : ℕ) : model_integral_le_pow L 0 j = L.G j := by
  cases j <;> rfl

private theorem variance_nonneg2 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ dyadicScale η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem approximation_on_diagonal (hPrimeBounds : PrimeParameterBounds) (hScaleBounds : ScaleBounds) (hHighLow : VarianceDistanceBound) :
    DiagonalApproximation := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V eventually_sizeParams_of_large_radius hV
  have hs : ArithmeticCore.Scales.ScaleBounds3 s := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_scale_bounds s adm.ok
  obtain ⟨hScaleGeOne, hScaleStep, -, unit, hScaleRatio, hScaleTail, -, -⟩ := hScaleBounds adm
  obtain ⟨y, eqv, controlled_approx_of_same_point, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have hIndexJ := hs.J
  have hLevelParam := hs.lambdaNNReal
  have hbase : 1 ≤ s.base_proof n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V eventually_sizeParams_of_large_radius fun ω => (hV ω).trans (by
    exact_mod_cast ImportedChain.budget_mono2 hbase (by unfold ex; omega))
  have hOneLeScaleReal : (1 : ℝ) ≤ widthDenominator n a s := by exact_mod_cast hScaleGeOne
  have hΘ : 1 ≤ auxiliary_structure_of_components a s := by linarith
  have hε0 : 0 < firstErrorBound n a s := hs.errorBound_pos _
  have hinv : (encoding_of_combined_input s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hLeOne : firstErrorBound n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : firstErrorBound n a s ≤ √(encoding_of_combined_input s * firstErrorBound n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hThetaPow : auxiliary_structure_of_components a s ^ j ≤ auxiliary_structure_of_components a s ^ n := pow_le_pow_right₀ hΘ hj
  have hXZero : 0 ≤ auxiliary_structure_of_components a s ^ j * √(encoding_of_combined_input s * firstErrorBound n a s) := by positivity
  have hCubeBound2 : auxiliary_structure_of_components a s ^ j * √(encoding_of_combined_input s * firstErrorBound n a s) * auxiliary_structure_of_components a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right hThetaPow (Real.sqrt_nonneg (encoding_of_combined_input s * firstErrorBound n a s))
    nlinarith
  have hENonneg : 0 < invLogPow s a := hs.errorBound_pos a
  have hEBound : invLogPow s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hLimit : encoding_of_combined_input s ^ a * invLogPow s a = 1 := by
    rw [ArithmeticCore.Scales.invLogPow, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : auxiliary_structure_of_components a s * invLogPow s a ^ 2 = encoding_of_combined_input s ^ 2 := by
    calc auxiliary_structure_of_components a s * invLogPow s a ^ 2 = encoding_of_combined_input s ^ 2 * (encoding_of_combined_input s ^ a * invLogPow s a) ^ 2 := by rw [auxiliary_structure_of_components]; ring
      _ = encoding_of_combined_input s ^ 2 := by rw [hLimit]; ring
  have hXE : auxiliary_structure_of_components a s ^ j * √(encoding_of_combined_input s * firstErrorBound n a s) * 10000 ≤ invLogPow s a ^ 2 := by
    have : auxiliary_structure_of_components a s ^ j * √(encoding_of_combined_input s * firstErrorBound n a s) * encoding_of_combined_input s ^ 2 ≤ invLogPow s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have hEpsAux2 : auxiliary_structure_of_components a s ^ j * firstErrorBound n a s ≤ auxiliary_structure_of_components a s ^ j * √(encoding_of_combined_input s * firstErrorBound n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have haLe4 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have hELocal : 100 ≤ invLogPow s a * s.lam := by
    have := adm.ok.pow_le_lam haLe4
    rw [pow_succ] at this
    nlinarith
  have hScaleBound6 : auxiliary_structure_of_components a s ^ j ≤ s.lam := by
    rw [auxiliary_structure_of_components, ← pow_mul]
    refine adm.ok.pow_le_lam ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : PowerOfTwoConstraints 10 s.J, (ApproxLe (auxiliary_structure_of_components a s ^ j * √(encoding_of_combined_input s * firstErrorBound n a s) * s.lam) (fun E => s.lambdaNNReal • (T.low p).G j E) (y p) ∧
      (ApproxLe (auxiliary_structure_of_components a s ^ j * √(encoding_of_combined_input s * firstErrorBound n a s) * s.lam) (y p) fun E => s.lambdaNNReal • model_integral_le_pow (T.high p) (j - j) j E) ∧
      ∀ E, Uniform2 E → norm2 (fixedProj (y p E)) ≤ 2 * (auxiliary_structure_of_components a s ^ j * firstErrorBound n a s * s.lam)) →
      ∀ E, Uniform2 E → dist (y p E) (s.lambdaNNReal • (T.low p).G j E) ≤ 3 / 5 * invLogPow s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, iterated_prepend_zero] at up
    have hFactor3 : 0 ≤ etaOfScale s := by unfold etaOfScale; positivity
    have hEtaLeOne : etaOfScale s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have hRatio2 : (2 : ℝ) / widthDenominator n a s ≤ 2 := div_le_self (by norm_num) hOneLeScaleReal
    have hInd2 : 0 ≤ dyadicScale (enlargedWidth n a s) :=
      variance_nonneg2 (add_nonneg hFactor3 (by positivity)) (show etaOfScale s + 2 / widthDenominator n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ encoding_of_combined_input s := (ArithmeticCore.Scales.nat_succ_le_T n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hMulEtaLeOne : (j : ℝ) * etaOfScale s ≤ 1 :=
      calc (j : ℝ) * etaOfScale s ≤ encoding_of_combined_input s * (encoding_of_combined_input s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hFactor3
        _ = (encoding_of_combined_input s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have swapLabel := hHighLow (T.high p) (T.low p) (hPrimeBounds adm p).2.2.1 (hPrimeBounds adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' hInd2).trans hScaleTail)
      ((mul_le_mul_of_nonneg_left hs.variance_le_two (Nat.cast_nonneg j)).trans hMulEtaLeOne) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (dyadicScale (enlargedWidth n a s) - dyadicScale (etaOfScale s)) ≤ invLogPow s a ^ 2 / 4 := by
      rcases le_total 0 (dyadicScale (enlargedWidth n a s) - dyadicScale (etaOfScale s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans hScaleRatio
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.lambdaNNReal • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at swapLabel ⊢
    rw [hLevelParam] at swapLabel
    set X := auxiliary_structure_of_components a s ^ j * √(encoding_of_combined_input s * firstErrorBound n a s)
    have hLowerBound : 0 ≤ s.lam := by linarith [sq_nonneg (encoding_of_combined_input s)]
    have hν : X * s.lam + 2 * (auxiliary_structure_of_components a s ^ j * firstErrorBound n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right hEpsAux2 hLowerBound]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) hENonneg.le hEBound]
    have h₂ : (X * s.lam + 2 * (auxiliary_structure_of_components a s ^ j * firstErrorBound n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (auxiliary_structure_of_components a s ^ j * firstErrorBound n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * invLogPow s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 hXZero]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * invLogPow s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * invLogPow s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (invLogPow s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * invLogPow s a ^ 2) := by linarith
        _ ≤ (3 / 5 * invLogPow s a * s.lam) ^ 2 := by linarith [sq_nonneg (invLogPow s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have hLowerBound : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < encoding_of_combined_input s) (by linarith : (0 : ℝ) < encoding_of_combined_input s)]
  have hLogNonneg6 : s.lambdaNNReal ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at hLevelParam; linarith
  have hTransport2 : ArithmeticCore.Scales.GoodApprox 𝒮 (9 * auxiliary_structure_of_components a s ^ j * firstErrorBound n a s + 9 * auxiliary_structure_of_components a s ^ j * firstErrorBound n a s)
      (auxiliary_structure_of_components a s ^ j * firstErrorBound n a s + 3 / 5 * invLogPow s a) (s.lambdaNNReal⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine ForMostGoodPrimes.mono (ForMostGoodPrimes.conj2 lift controlled_approx_of_same_point) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (RowInterpolation.nondegenerate_reduce hj hE.1)
    rw [← (𝒮 p).dist_pushforward, ImportedHeightTransferSite.pushforward_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := MetricCone.dist_smul_smul s.lambdaNNReal (A.restrictValue p.1 (s.lambdaNNReal⁻¹ • u)) ((𝒮 p).shiftIncrement ((𝒮 p).T.G j E))
    rw [ArithmeticModel.reduce_smul, smul_smul, mul_inv_cancel₀ hLogNonneg6, one_smul, hLevelParam, ← ArithmeticModel.reduce_smul, T.link p j] at h₃
    show dist _ ((𝒮 p).shiftIncrement ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) hLowerBound
  have hTwoLeE : invLogPow s a ^ 2 ≤ invLogPow s a := pow_le_of_le_one hENonneg.le hEBound two_ne_zero
  have hHundredLe3 : 100 * invLogPow s a ≤ 1 := hs.hundred_mul_errorBound_le_one adm.accuracy
  obtain ⟨G, hG, hGApprox⟩ := ArithmeticCore.Scales.eventually_scale_iff.1 (ArithmeticCore.Scales.eventually_approx_bounded_radius (n := n) hA (le_refl 10) 1
    (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.G_norm_sq_and_moments _ hj E hE).2, ArithmeticCore.Scales.eventually_scale_iff.1 (ArithmeticCore.Scales.eventually_tower_norm_le_one n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.up_symmetric _ hj).outputNode E hE).mean2⟩) eventually_sizeParams_of_large_radius (by linarith) (by linarith) (hu.smul hA s.lambdaNNReal⁻¹) hTransport2
  have hti : s.invLambdaPow 1 * (invLogPow s a * s.lam) = invLogPow s a := by
    rw [show s.invLambdaPow 1 * (invLogPow s a * s.lam) = invLogPow s a * (s.lam * s.invLambdaPow 1) by ring, hs.lam_mul_exceptionRate_one, mul_one]
  have haSome := mul_le_mul_of_nonneg_left hELocal (hs.exceptionRate_pos 1).le
  refine ⟨G, hG.mono le_rfl ?_, hGApprox.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, hLevelParam]
  calc s.lam⁻¹ * (3 * auxiliary_structure_of_components a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.hundred_le_lam]
    _ = s.lam ^ 256 := by ring
end ArithmeticCore.E.PreliminaryApproximation
