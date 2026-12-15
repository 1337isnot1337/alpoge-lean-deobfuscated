/- Reading edition
Shows the iteration hypotheses give the derived data together with a lower level budget
guaranteeing the threshold stays below U minus accumulated logarithmic losses.
-/

module
public import P.Zeta.T.TruncationErrorBudgetEstimates
public import P.Zeta.S.StageDegreeWeightIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound.IterationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.ProfileFamilyConstruction ZetaTheory.MatrixExpBound

set_option maxHeartbeats 800000 in
theorem iteration_budget_bounds (supportedSet degree10 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supportedSet + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : IterationHypotheses (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : IterationNumericFacts supportedSet c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (2 * (thetaPowerCeil supportedSet Θ : ℝ) * hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) ≤ 2 ^ G) ∧
    (stageDegreeBound2 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) +
      shiftedWeightSum η m f m) + L.sum * truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ)
      (Θ ^ (-c₁) / 4) (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) ∧
    (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (jointJetMatrix supportedSet h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4) ∧
    (ε + L.sum * ((Θ ^ 4) ^ supportedSet * (Real.sqrt (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4) ∧
    ((Θ + 2) * Real.log 2 + (Real.log (thetaPowerCeil supportedSet Θ) + (70 + supportedSet) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (degree10 + 30) * Real.log sc.T) + (L.sum * (Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U) ∧
    (0 ≤ stageDegreeBound2 h η m f e E) ∧
    (0 ≤ truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ) (Θ ^ (-c₁) / 4)
      (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (jointJetMatrix supportedSet h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ supportedSet * (Real.sqrt (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (thetaPowerCeil supportedSet Θ) + (70 + supportedSet) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (degree10 + 30) * Real.log sc.T) ∧
    (stageDegreeBound2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) +
      L.sum * truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ) (Θ ^ (-c₁) / 4)
        (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) ∧
    (lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) := by
  have hc' : 1000000 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1) ≤ c := by
    have h := hc
    norm_num at h
    omega
  have hMillionMulLeC : 10 ^ 6 * (supportedSet + ⌈c₁⌉₊ + 1) ≤ c := by norm_num; omega
  have hBillionLeTheta : (10 : ℝ) ^ 9 ≤ Θ := F.hThetaLarge4
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hBillionLeTheta
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) F.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTenPowElevenLeT : (10 : ℝ) ^ 11 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) F.hundred_le_T
  have hcR : (1000000 : ℝ) ≤ c := by exact_mod_cast (show 1000000 ≤ c by omega)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hMillionLogTLeThreeTheta : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hcR hLogTNonneg) F.logT2
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := F.hThetaPowLeT7 2 (by omega)
  have hBillionThetaLeThetaSq : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hBillionLeTheta hThetaPos.le
    linarith
  have hBillionThetaLeT : (10 : ℝ) ^ 9 * Θ ≤ sc.T := by linarith
  have hTCubeLeH : sc.T ^ 3 ≤ h := F.T_pow 3 (by omega)
  have hTLeCube : sc.T ≤ sc.T ^ 3 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ hOneLeT : (1 : ℝ) ≤ sc.T ^ 2) hTPos.le
    linarith
  have hh : (10 : ℝ) ^ 11 ≤ h := by linarith
  have hHNonneg : 0 ≤ h := by linarith
  have hSumNonneg : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hlen : (L.length : ℝ) ≤ 2 * Θ := F.hLenLeN.trans F.hNLeTwoTheta
  have hProdCardNonneg : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have hProdCardLeT : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    linarith [F.hMLePow, F.hCardLower, mul_le_mul_of_nonneg_left hOneLeTheta hProdCardNonneg]
  have hmLeTheta : (m : ℝ) ≤ Θ := by
    have := F.hMSqLeTheta
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have hThetaInvLe : Θ⁻¹ ≤ 1 / 100 := by
    have h1 : Θ⁻¹ * Θ = 1 := inv_mul_cancel₀ hThetaPos.ne'
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ Θ by linarith) (inv_nonneg.2 hThetaPos.le)
    linarith
  have hEtaLeHundredth : η ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeTheta (show -(c : ℝ) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith [F.etaLe]
  obtain ⟨hDData, hD0, hD', hw0, hWeightBound⟩ :=
    stageDegree_shift_identity_and_bounds hHNonneg F.etaPos hEtaLeHundredth H.joinShiftedUnit H.stage_identity H.power_bound F.hErrorScaleBound H.hENonneg4 H.E_le_of_singletons hOneLeTheta hmLeTheta
  obtain ⟨hK0, hKSpec, hKAux, -⟩ := truncationErrorBudget_nonneg_and_small supportedSet c₁ hc₁ c hMillionMulLeC F
  have hTPowMulLogCubeNonneg : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hOneLeT)))
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hWittWeightLeCard : shiftedWeightSum η m f m ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [hcard]
    have := hWeightBound m
    have : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
    linarith
  have hHLogTwoWeightLeHCard : h * Real.log 2 * shiftedWeightSum η m f m ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_right hLogTwoLeOne (hw0 m)
    exact mul_le_mul_of_nonneg_left (by linarith) hHNonneg
  have hHCardDivLeHCard : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) :=
    div_le_self (mul_nonneg hHNonneg hProdCardNonneg) (by linarith)
  have key : 4 * (h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2) ≤ (h * sc.T) ^ 3 / 10 ^ 10 := by
    have e0 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ≤ sc.T ^ 3 := by
      have := mul_le_mul hProdCardLeT hThetaSqLeT (by positivity) hTPos.le
      have h23 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ hOneLeT (by norm_num)
      linarith
    have e1 := mul_le_mul_of_nonneg_left e0 hHNonneg
    have e2 : 0 ≤ h * sc.T ^ 3 * (h ^ 2 - 4 * 10 ^ 10) :=
      mul_nonneg (mul_nonneg hHNonneg (pow_nonneg hTPos.le 3))
        (by have := mul_le_mul hh hh (by norm_num) hHNonneg; linarith)
    linarith
  have hScaledCardLe : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg hHNonneg hProdCardNonneg) (one_le_pow₀ hOneLeTheta)
  have hs1 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) by linarith [F.hCardLower])
    rwa [Real.sqrt_one] at this
  have hq : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ := by
    rw [Real.sqrt_mul hProdCardNonneg]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_left hLogTwoLeOne (show (0 : ℝ) ≤ Θ + 2 by linarith)
          linarith)
      _ = Θ := Real.sqrt_sq hThetaPos.le
  have hLogTSq : Real.log (sc.T ^ 2) = 2 * Real.log sc.T := by
    rw [Real.log_pow]
    norm_num
  have hSqrtLogTermNonneg : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (by rw [hLogTSq]; linarith)
  have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ≤ 2000 * (Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ) * (6 * Θ / 1000000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (by rw [hLogTSq]; linarith)
      (by rw [hLogTSq]; linarith) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hThetaPos.le))
  have hProductBound := mul_le_mul F.hNLeTwoTheta hA hSqrtLogTermNonneg (by linarith)
  have hx0 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 hTPos.le
  have hTMulInv : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ hTPos.ne'
  have hTMulInvSq : sc.T * sc.T⁻¹ ^ 2 = sc.T⁻¹ := by rw [sq, ← mul_assoc, hTMulInv, one_mul]
  have hyx : (sc.T ^ 2)⁻¹ = sc.T⁻¹ ^ 2 := (inv_pow sc.T 2).symm
  have hy0 : 0 ≤ (sc.T ^ 2)⁻¹ := by positivity
  have hTenPowElevenInvTLeOne : 10 ^ 11 * sc.T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hTenPowElevenLeT hx0]
  have hx2 : sc.T⁻¹ ^ 2 ≤ sc.T⁻¹ / 10 ^ 11 := by linarith [mul_le_mul_of_nonneg_left hTenPowElevenInvTLeOne hx0]
  have hy1 : (sc.T ^ 2)⁻¹ ≤ 1 := by rw [hyx]; linarith
  have hThetaInvTSqBound : Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ / 10 ^ 9 := by
    rw [hyx]
    linarith [mul_le_mul_of_nonneg_right hBillionThetaLeT (sq_nonneg sc.T⁻¹)]
  have hLengthScaledLe : (L.length : ℝ) * (sc.T ^ 2)⁻¹ ≤ 2 * Θ := by
    have := mul_le_of_le_one_right hlen0 hy1
    linarith
  have hHundredThetaSqrtCardBound : 100 * (Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hHundredLeThetaSq : (100 : ℝ) ≤ Θ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hHundredLeThetaSq (mul_nonneg hThetaPos.le (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)))]
  have hThetaLeThetaSqrtCard : Θ ≤ Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := le_mul_of_one_le_right hThetaPos.le hs1
  have hρ := mul_le_mul_of_nonneg_right H.hRhoLeTheta2 (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ))
  have hp : 0 < h / Θ ^ (4 * supportedSet + 10) := div_pos (by linarith) (pow_pos hThetaPos _)
  have hThirtyDivJetBound : 30 / (jointJetMatrix supportedSet h Θ : ℝ) ≤ 30 * Θ ^ (4 * supportedSet + 10) / h := by
    calc 30 / (jointJetMatrix supportedSet h Θ : ℝ) ≤ 30 / (h / Θ ^ (4 * supportedSet + 10)) := div_le_div_of_nonneg_left (by norm_num) hp F.hAuxCondition4
      _ = 30 * Θ ^ (4 * supportedSet + 10) / h := by rw [div_div_eq_mul_div]
  have hpT : Θ ^ (4 * supportedSet + 11) / h ≤ sc.T⁻¹ ^ 2 := by
    have hThetaPowLeT : Θ ^ (4 * supportedSet + 11) ≤ sc.T := F.hThetaPowLeT7 _ (by omega)
    calc Θ ^ (4 * supportedSet + 11) / h ≤ sc.T / h := div_le_div_of_nonneg_right hThetaPowLeT hHNonneg
      _ ≤ sc.T / sc.T ^ 3 := div_le_div_of_nonneg_left hTPos.le (pow_pos hTPos 3) hTCubeLeH
      _ = sc.T⁻¹ ^ 2 := by field_simp <;> ring
  have hThetaMulThirtyDivJetBound : Θ * (30 / (jointJetMatrix supportedSet h Θ : ℝ)) ≤ sc.T⁻¹ / 10 ^ 9 := by
    have a1 := mul_le_mul_of_nonneg_left hThirtyDivJetBound hThetaPos.le
    have a2 : Θ * (30 * Θ ^ (4 * supportedSet + 10) / h) = 30 * (Θ ^ (4 * supportedSet + 11) / h) := by ring
    rw [a2] at a1
    linarith
  have hThirtyDivJetNonneg : 0 ≤ 30 / (jointJetMatrix supportedSet h Θ : ℝ) := by positivity
  have hNO := mul_le_mul_of_nonneg_right F.hNLeTwoTheta (show 0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (jointJetMatrix supportedSet h Θ : ℝ) by positivity)
  have hLengthMulInvTSqBound := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * (sc.T ^ 2)⁻¹ by positivity)
  have hcc : (c : ℝ) - c₁ ≥ 1 := by
    have h1 : c₁ ≤ ⌈c₁⌉₊ := Nat.le_ceil c₁
    have h2 : ((⌈c₁⌉₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast (show ⌈c₁⌉₊ + 1 ≤ c by omega)
    linarith
  have hsplit : Θ ^ (-(c : ℝ)) = Θ ^ (-c₁) * Θ ^ (-((c : ℝ) - c₁)) := by
    rw [← Real.rpow_add hThetaPos]
    congr 1
    ring
  have hB : Θ ^ (-((c : ℝ) - c₁)) ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeTheta (show -((c : ℝ) - c₁) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hc0 : 0 ≤ Θ ^ (-c₁) := Real.rpow_nonneg hThetaPos.le _
  have hε : ε ≤ Θ ^ (-c₁) / 100 := by
    have := H.hEpsilonBound2
    rw [hsplit] at this
    linarith [mul_le_mul_of_nonneg_left hB hc0]
  have hX1 : (1 : ℝ) ≤ (Θ ^ 4) ^ supportedSet * Θ ^ 20 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hOneLeTheta)) (one_le_pow₀ hOneLeTheta)
  have hOneLeDegreeBound : (1 : ℝ) ≤ (thetaPowerCeil supportedSet Θ : ℝ) := le_trans hX1 F.kLowerBound
  have hDegreeBoundLeT : (thetaPowerCeil supportedSet Θ : ℝ) ≤ sc.T := by
    have e : (Θ ^ 4) ^ supportedSet * Θ ^ 20 * Θ = Θ ^ (4 * supportedSet + 21) := by ring
    have h1 : Θ ^ (4 * supportedSet + 21) ≤ sc.T := F.hThetaPowLeT7 _ (by omega)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (by linarith : (0 : ℝ) ≤ (Θ ^ 4) ^ supportedSet * Θ ^ 20)
    linarith [F.hKLe11]
  have hLogDegreeBoundNonneg : 0 ≤ Real.log (thetaPowerCeil supportedSet Θ : ℝ) := Real.log_nonneg hOneLeDegreeBound
  have hLogKLeLogT : Real.log (thetaPowerCeil supportedSet Θ : ℝ) ≤ Real.log sc.T := Real.log_le_log (by linarith) hDegreeBoundLeT
  have hAU : (L.sum : ℝ) * (Real.log (thetaPowerCeil supportedSet Θ : ℝ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) ≤ Θ ^ 2 := by
    have p1 := mul_le_mul_of_nonneg_right F.hNLeTwoTheta (show 0 ≤ Real.log (thetaPowerCeil supportedSet Θ : ℝ) + 50 * Real.log sc.T by linarith)
    have p2 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10 * Real.log sc.T by linarith)
    have hThetaMulBound := mul_le_mul_of_nonneg_left hLogKLeLogT hThetaPos.le
    have hThetaMulLogTBound := mul_le_mul_of_nonneg_left hMillionLogTLeThreeTheta hThetaPos.le
    linarith
  have h5 : Θ ^ 5 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ 10000 ≤ sc.T := F.hThetaPowLeT7 10000 (by omega)
    have h2 := Real.rpow_le_rpow (pow_nonneg hThetaPos.le _) h1 (show (0 : ℝ) ≤ 1 / 2000 by norm_num)
    have h3 : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
      rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul hThetaPos.le, ← Real.rpow_natCast Θ 5]
      norm_num
    rwa [h3] at h2
  have hTRootNonneg : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hFortyThetaFourLe : 40 * Θ ^ 4 ≤ Θ ^ 5 := by
    linarith [mul_le_mul_of_nonneg_left (show (40 : ℝ) ≤ Θ by linarith) (pow_nonneg hThetaPos.le 4)]
  have hThetaSqLeFourth : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hThetaLeFourth : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ hOneLeTheta (show 1 ≤ 4 by norm_num)
  have hTwoThetaSqLe : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (sq_nonneg Θ)]
  have hSixThetaLe : 6 * Θ ≤ Θ ^ 2 := by linarith
  have hThetaCubeNonneg : 0 ≤ Θ ^ 3 := pow_nonneg hThetaPos.le 3
  have hU := H.hULower7
  have hScaledLogTwo := mul_le_mul_of_nonneg_left hLogTwoLeOne (show (0 : ℝ) ≤ Θ + 2 by linarith)
  have hSeventyAddParamLogTBound : ((70 : ℝ) + supportedSet) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 70 + supportedSet ≤ c by omega)) hLogTNonneg) F.logT2
  have hShiftedLogTLe : ((degree10 : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show degree10 + 30 ≤ c by omega)) hLogTNonneg) F.logT2
  have hCSAddThirtyLogTBound : ((cS : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show cS + 30 ≤ c by omega)) hLogTNonneg) F.logT2
  have hlo := H.lo_le
  have hLoNonneg : 0 ≤ lo := le_trans H.hZcNonneg H.hScaleCondition5
  have hOOneNonneg : 0 ≤ o₁ sc := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTPos.le _
  have hG : 2 * (thetaPowerCeil supportedSet Θ : ℝ) * hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) ≤ 2 ^ G := by
    have hDegreeBoundPos : (0 : ℝ) < (thetaPowerCeil supportedSet Θ : ℝ) := by linarith
    calc 2 * (thetaPowerCeil supportedSet Θ : ℝ) * hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) ≤ 2 * (thetaPowerCeil supportedSet Θ : ℝ) * (2 ^ G / (2 * (thetaPowerCeil supportedSet Θ : ℝ))) :=
          mul_le_mul_of_nonneg_left (by unfold hAdjacentPair; exact min_le_left _ _) (by positivity)
      _ = 2 ^ G := by field_simp
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_, hD0, ⟨hK0, hTPowMulLogCubeNonneg, hSqrtLogTermNonneg, hy0, by positivity, by positivity, ?_, hOOneNonneg,
    by linarith, by linarith, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact add_nonneg (mul_nonneg (pow_nonneg (pow_nonneg hThetaPos.le 4) supportedSet)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg F.etaPos.le _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (by norm_num) hOOneNonneg)
  · have := mul_nonneg (show (0 : ℝ) ≤ 70 + supportedSet by positivity) hLogTNonneg
    have := pow_nonneg hThetaPos.le 4
    linarith
  · have := mul_nonneg (show (0 : ℝ) ≤ degree10 + 30 by positivity) hLogTNonneg
    linarith
  · linarith [mul_nonneg hHNonneg hProdCardNonneg]
  · intro s hs
    have hq : Real.log (2 ^ e' s) ≤ Θ := by
      rw [Real.log_pow]
      have := F.hErrorScaleBound s hs
      have := mul_le_mul_of_nonneg_left hLogTwoLeOne (Nat.cast_nonneg (e' s) : (0 : ℝ) ≤ e' s)
      linarith
    linarith
  · linarith

end ZetaTheory.MatrixExpBound.IterationAssembly
