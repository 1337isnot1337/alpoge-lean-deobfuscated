/- Reading edition
Bounds the shifted comparison with an admissible stack by a constant times the two stage
errors plus a low digit sum, scaled by the square root of the index count.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.R.RescaledExcessProfileIdentities
public import P.Zeta.S.StageBoundedProfileApproximants
public import P.Zeta.P.ProfileTransportAndStackedErrors
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.M.ModulusChangeForCappedStacks
public import P.Zeta.R.RegularScalingApprox
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.E.ErrorBudgetSimplification

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

set_option maxHeartbeats 800000 in
theorem shift_comparison_of_stage (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2))
      (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    ∀ ζ₁ : ∀ α : σ₀ × Fin (r + 1), CellStableFamily w sc q₁ ((extendedProfile3 r η k₀ α.2).toBoundedStep h η), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₁ α)) →
      Le liftAdd (rescaledModulusChange q₁ Y.y) (StructuralData.stack fun α => (ζ₁ α).toStructuralData)
        ((C * δ₁ + C * em + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨threshold3, hCeMin⟩ := StageProfileExistence.stage_scale_and_profile_existence hH
  refine ⟨threshold3, 10, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hCeMin ce hce
  refine ⟨c₁ + 2500, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ Condition const2 em H Y hY2 hApproxFamily2
  obtain ⟨hT, hcell⟩ := hc₁ c (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em H
  have hThetaOne : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := H.step.ge
  have hThetaPowLe : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ hThetaOne (by omega)) H.step.pow_le
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hThetaOne) hThetaPowLe
  have hTNonneg : (0 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTNonneg (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hThetaPowLe
  have hThetaTwentyLe : Θ ^ 20 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTNonneg (by norm_num),
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hThetaPowLe
  have hThetaLeRoot : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by nlinarith) key
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names hThetaLeRoot
  have hOneLeQ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hQOnePos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hQOneLeQ : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hQOnePos.le (one_le_pow₀ hOneLeT)) H.qBound2
  have hLogQLe : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.qCondition hThetaLeRoot
  have hLogQOneLe : Real.log q₁ ≤ Θ := le_trans (Real.log_le_log hQOnePos hQOneLeQ) H.qCondition
  have hQOneLeMul : (q₁ : ℝ) ≤ q₁ * sc.T ^ 11 := le_mul_of_one_le_right hQOnePos.le (one_le_pow₀ hOneLeT)
  have hQOneLeQMul : (q₁ : ℝ) ≤ q * sc.T ^ 11 := le_trans hQOneLeQ (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hOneLeT))
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) H.scale9.hPowLeH
  have hLogTLe : Real.log sc.T ≤ Θ :=
    le_trans (Real.log_le_log hTPos (le_mul_of_one_le_left hTNonneg hOneLeH)) H.step.hT
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.weightSum3
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
    have hPSecond := (sc.bounded2 P hP).2
    linarith
  have hTPowLeQOne : sc.T ^ 20 ≤ (q₁ : ℝ) := by
    have a1 : sc.T ^ 20 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
    have a2 : sc.T ^ c ≤ (h * sc.T) ^ c := pow_le_pow_left₀ hTNonneg (le_mul_of_one_le_left hTNonneg hOneLeH) c
    have a3 : (h * sc.T) ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
      le_mul_of_one_le_left (pow_nonneg (mul_nonneg (by linarith) hTNonneg) _) (one_le_pow₀ hY)
    linarith [H.qOneLower]
  have hTLeCeil : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one hTNonneg; linarith
  have hCeilTPos : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by linarith
  have hCeilPowPos : 0 < ⌈sc.T⌉₊ ^ 10 := pow_pos (Nat.cast_pos.mp hCeilTPos) 10
  have hTGe2048 : (2048 : ℝ) ≤ sc.T := le_trans (by nlinarith) (le_trans (pow_le_pow_right₀ hThetaOne (by norm_num : 2 ≤ 2000)) hThetaPowLe)
  have hCeilPowLe : ⌈sc.T⌉₊ ^ 10 ≤ q₁ := by
    have : ((⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ q₁ := by
      push_cast
      calc (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ hCeilTPos.le hN2 10
        _ = 1024 * sc.T ^ 10 := by ring
        _ ≤ sc.T ^ 10 * sc.T ^ 10 := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeT 10)
        _ = sc.T ^ 20 := by ring
        _ ≤ q₁ := hTPowLeQOne
    exact_mod_cast this
  have hOneLeQuot : 1 ≤ q₁ / ⌈sc.T⌉₊ ^ 10 := Nat.div_pos hCeilPowLe hCeilPowPos
  haveI : NeZero (q₁ / ⌈sc.T⌉₊ ^ 10) := ⟨by omega⟩
  have hOneLeQuotientReal : (1 : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by exact_mod_cast hOneLeQuot
  have hQuotMulLe : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ q₁ := by
    have hm : q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 ≤ q₁ := Nat.div_mul_le_self q₁ _
    calc ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by
          gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ q₁ := by exact_mod_cast hm
  have h2' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    have hlt := Nat.lt_div_mul_add (a := q₁) hCeilPowPos
    have hlt' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 + (⌈sc.T⌉₊ : ℝ) ^ 10 := by
      have := (Nat.cast_le (α := ℝ)).mpr hlt.le
      push_cast at this
      exact this
    have hCeilPowNonneg : (0 : ℝ) ≤ (⌈sc.T⌉₊ : ℝ) ^ 10 := by positivity
    have hCeilTPowLe : (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ hCeilTPos.le hN2 10
    have hTPowNonneg : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc (q₁ : ℝ) ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by nlinarith
      _ ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2 * sc.T) ^ 10 := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2048 * sc.T ^ 10) := by ring
      _ ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (sc.T * sc.T ^ 10) := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by ring
  have hQuotMulFourLe : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 4 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (by positivity)) hQuotMulLe
  have hLogQuotLe : Real.log ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hOneLeT)) hQuotMulLe))
      hLogQOneLe
  haveI : NeZero (q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne q) hCeilPowPos.ne'⟩
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
  have hLogProdLe : Real.log ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hLogCeilLe : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 1 + Θ := by
      calc Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log (2 * sc.T) := Real.log_le_log hCeilTPos hN2
        _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Θ := add_le_add (le_trans Real.log_two_lt_d9.le (by norm_num)) hLogTLe
    push_cast
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have := H.qCondition
    push_cast
    nlinarith
  have hQOneLeScaledQMul : (q₁ : ℝ) ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    refine le_trans hQOneLeQMul ?_
    gcongr
    exact_mod_cast Nat.le_mul_of_pos_right q hCeilPowPos
  set q₁' := q₁ / ⌈sc.T⌉₊ ^ 10 with hQOnePrimeDef
  set Q₂ := q * ⌈sc.T⌉₊ ^ 10 with hQTwoDef2
  have hEachStep : ∀ i : ℕ, (auxiliaryBandProfile r η k₀ i).withinBounds r k₀ ⌈Real.log 2 / η⌉ :=
    fun i => ProfileTransport.indexed_weights_within_bounds r H.hOneLeR2 H.etaPos H.hKZeroNonpos i
  have hMonoClass2 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
      ∃ ζ : CellStableFamily w sc Q (fun j μ => f ((auxiliaryBandProfile r η k₀ i).toBoundedStep h η j μ)), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro i f hErrorNonneg19 hfm hf1 Q _ hQ hQLowerBound2
    have := (hcell _ (ProfileTransport.within_bounds_map_of_monotone2 (hEachStep i) f hErrorNonneg19 hfm fun x hx => le_trans (hfm hx) hf1)).1 Q hQ hQLowerBound2
    rwa [ProfileTransport.to_bounded_step_map _ f hErrorNonneg19] at this
  have hMonoClass : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.VanishingWeights sc Q (fun j μ => f ((auxiliaryBandProfile r η k₀ i).toBoundedStep h η j μ))) := by
    intro i f hErrorNonneg19 hfm hf1 Q _ hQ hQLowerBound2
    have := (hcell _ (ProfileTransport.within_bounds_map_of_monotone2 (hEachStep i) f hErrorNonneg19 hfm fun x hx => le_trans (hfm hx) hf1)).2 Q hQ hQLowerBound2
    rwa [ProfileTransport.to_bounded_step_map _ f hErrorNonneg19] at this
  have nn : ∀ {a b : ℝ≥0}, (a : ℝ) ≤ b → a ≤ b := fun h => NNReal.coe_le_coe.mp h
  have hMonoId : Monotone fun x : ℝ≥0 => x := monotone_id
  have hMonoHalf : Monotone fun x : ℝ≥0 => 1 / 2 * x := fun a b hab => by dsimp only; gcongr
  have mM : Monotone fun x : ℝ≥0 => min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have hMonoHalfSub : Monotone fun x : ℝ≥0 => 1 / 2 * x - 1 / 10 := fun a b hab => by dsimp only; gcongr
  have hMonoQuarter : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have hMonoHalfMin : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have hMonoHalfSum : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + (1 / 2 * x - 1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have hHalfSumMono : Monotone fun x : ℝ≥0 => 1 / 2 * (x + 1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have hMonoTenMin : Monotone fun x : ℝ≥0 => 10 * min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have hCappedSumMono : Monotone fun x : ℝ≥0 => 1 / 2 * (min (1 / 2 * x) (1 / 10) + 10 * min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have hHalfLeOne2 : (1 / 2 * 1 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have bM : min (1 / 2 * 1 : ℝ≥0) (1 / 10) ≤ 1 := le_trans (min_le_right _ _) (nn (by norm_num))
  have hHalfSubLeOne : (1 / 2 * 1 - 1 / 10 : ℝ≥0) ≤ 1 := le_trans tsub_le_self hHalfLeOne2
  have hQuarterLeOne : (1 / 2 * (1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have hHalfMinLeOne : (1 / 2 * (1 / 2 * 1 + min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have hHalfSumLeOne : (1 / 2 * (1 / 2 * 1 + (1 / 2 * 1 - 1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact tsub_le_self) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 2 * 1) : ℝ≥0) : ℝ) ≤ 1))
  have hHalfSumOne : (1 / 2 * (1 + 1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have hTenMinLeOne : (10 * min (1 / 2 * 1) (1 / 10) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((10 * (1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have hCappedSumOne : (1 / 2 * (min (1 / 2 * 1) (1 / 10) + 10 * min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _)
      (nn (by norm_num : ((1 / 2 * (1 / 10 + 10 * (1 / 10)) : ℝ≥0) : ℝ) ≤ 1))
  choose ζ₁ hζ₁ using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ rfl hMonoId (le_refl _) q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ ((auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ)
  choose gradedData hZetaMemA using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) hMonoHalf hHalfLeOne2 q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ)
  choose halfApprox hHalfApproxSpec using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) hHalfSumMono hHalfSumOne q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ ((1 / 2 : ℝ≥0) • ((auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η +
        (1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η)), PrimePowerApproximation.CellApproximationBounds ζ)
  choose hZetaMem2 hZeta7 using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) mM bM q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ (fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0)),
        PrimePowerApproximation.CellApproximationBounds ζ)
  choose chosenFamily hMem38 using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) hMonoHalfSub hHalfSubLeOne q₁' h2' hLogQuotLe :
      ∃ ζ : CellStableFamily w sc q₁' (fun m μ => ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ - (1 / 10 : ℝ≥0)),
        PrimePowerApproximation.CellApproximationBounds ζ)
  choose hApproxBase hApproxLeft using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) hMonoHalfSub hHalfSubLeOne q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ (fun m μ => ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ - (1 / 10 : ℝ≥0)),
        PrimePowerApproximation.CellApproximationBounds ζ)
  choose hApproxRight hApproxUpper using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) hMonoQuarter hQuarterLeOne q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η)), PrimePowerApproximation.CellApproximationBounds ζ)
  choose hApproxMiddle hApproxJoint using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) hMonoHalfMin hHalfMinLeOne q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0))), PrimePowerApproximation.CellApproximationBounds ζ)
  choose hApproxLower hApproxFinal using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) hMonoHalfSum hHalfSumLeOne q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ - (1 / 10 : ℝ≥0))), PrimePowerApproximation.CellApproximationBounds ζ)
  choose tenApprox hTenApproxSpec using fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass2 α.2 _ (by simp) hCappedSumMono hCappedSumOne q₁ hQOneLeMul hLogQOneLe :
      ∃ ζ : CellStableFamily w sc q₁ ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0))),
        PrimePowerApproximation.CellApproximationBounds ζ)
  have FiniteIndexZilberPink := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ rfl hMonoId (le_refl _) q hQOneLeQMul hLogQLe : Nonempty (w.VanishingWeights sc q ((auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η)))
  have hasModularRealizations := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) hMonoHalf hHalfLeOne2 q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η)))
  have hHalfSumApprox := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) hHalfSumMono hHalfSumOne q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q ((1 / 2 : ℝ≥0) • ((auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η +
        (1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η))))
  have hApproxFirst := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) mM bM q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q (fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0))))
  have hMApproxQTwo := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) mM bM Q₂ hQOneLeScaledQMul hLogProdLe :
      Nonempty (w.VanishingWeights sc Q₂ (fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0))))
  have FS := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) hMonoHalfSub hHalfSubLeOne q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q (fun m μ => ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ - (1 / 10 : ℝ≥0))))
  have hAuxApprox := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) hMonoQuarter hQuarterLeOne q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η))))
  have hKappaApprox := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) hMonoHalfMin hHalfMinLeOne q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0)))))
  have hScaleApprox := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) hMonoHalfSum hHalfSumLeOne q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ - (1 / 10 : ℝ≥0)))))
  have hApproxSecond := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) hMonoTenMin hTenMinLeOne q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q ((10 : ℝ≥0) •
        fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0))))
  have hCappedSumApprox := fun α : σ₀ × Fin (r + 1) =>
    (hMonoClass α.2 _ (by simp) hCappedSumMono hCappedSumOne q hQOneLeQMul hLogQLe :
      Nonempty (w.VanishingWeights sc q ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0)))))
  have L1 := Y.upper ζ₁ hζ₁
  have hYLeHalf : Le liftAdd Y.y (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ₁ α).toStructuralData))
      (δ₁ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) :=
    ⟨L1.1, fun A X hX => by simpa only [ProfileTransport.zero_const_add_apply] using L1.2 A X hX⟩
  have N2 := ProfileTransport.controlledApprox_smul_stack (1 / 2) (F := fun α => (ζ₁ α).toStructuralData) (G := fun α => (gradedData α).toStructuralData)
    (fun α => PrimePowerApproximation.smul_regular_approx (1 / 2) (Q := q) H.qBound2 hLogQLe hT (FiniteIndexZilberPink α).some (hasModularRealizations α).some (hHalfSumApprox α).some (hHalfApproxSpec α)
      (hζ₁ α) (hZetaMemA α))
  have L2 := le_of_close_right hYLeHalf N2
  have hPerturbation := PrimePowerApproximation.le_changeModulus (q' := fun _ => q₁) (q₁ := fun _ => q₁) (q₁' := fun _ => q₁') (1 / 10) Y.y
    (StructuralData.stack fun α => (gradedData α).toStructuralData) L2 Y.mod hT hσ (fun _ => H.qBound2) (fun _ => hQuotMulLe) (fun _ => hQuotMulLe)
  have hTInvLeTenth : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have : (sc.T)⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ hTPos (by norm_num)]
      norm_num
      linarith
    exact_mod_cast this
  have hTenthLeOne : (1 / 10 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have hAdjointTrace := PrimePowerApproximation.controlled_approx_change_modulus_stack (q := fun _ : σ₀ × Fin (r + 1) => q₁) (q' := fun _ => q₁') (Q := fun _ => q)
    (a := fun α => (1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) (θ := 1 / 10) hTInvLeTenth hTenthLeOne hT hσ
    gradedData hZetaMem2 chosenFamily hApproxBase hZetaMemA hZeta7 hMem38 hApproxLeft hApproxRight hApproxMiddle hApproxLower hApproxUpper hApproxJoint hApproxFinal (fun _ => hQuotMulFourLe) (fun _ => H.qBound2)
    (fun _ => hLogQLe) (fun α => ⟨hasModularRealizations α, hApproxFirst α, FS α⟩) (fun α => ⟨hAuxApprox α, hKappaApprox α, hScaleApprox α⟩) (fun _ => Q₂)
    (fun _ => hQ₂) (fun _ => hLogProdLe) hMApproxQTwo
  have hCombinedBound := le_of_close_right hPerturbation hAdjointTrace
  have hScaledBounds := le_smul hCombinedBound 10
  have hBoundedStepEq : ∀ α : σ₀ × Fin (r + 1), (extendedProfile3 r η k₀ α.2).toBoundedStep h η =
      (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (auxiliaryBandProfile r η k₀ α.2).toBoundedStep h η) m μ) (1 / 10 : ℝ≥0) := by
    intro α
    rw [roundingExcess_eq_scaled_cap r H.hOneLeR2 η k₀ α.2]
    exact ProfileTransport.to_bounded_step_map _ (fun x => 10 * min (1 / 2 * x) (1 / 10)) (by simp) h η
  have hSmulTen := ProfileTransport.controlledApprox_smul_stack (10 : ℝ≥0) (F := fun α => (hZetaMem2 α).toStructuralData)
    (G := fun α => (ProfileTransport.castProfile (hBoundedStepEq α) (hY2 α)).toStructuralData)
    (fun α => PrimePowerApproximation.smul_regular_approx 10 (Q := q) H.qBound2 hLogQLe hT (hApproxFirst α).some (hApproxSecond α).some (hCappedSumApprox α).some (hTenApproxSpec α) (hZeta7 α)
      (ProfileTransport.admissible_castProfile (hBoundedStepEq α) (hApproxFamily2 α)))
  have hFinalBound := le_of_close_right hScaledBounds hSmulTen
  have hpi : (StructuralData.stack fun α => (ProfileTransport.castProfile (hBoundedStepEq α) (hY2 α)).toStructuralData) = StructuralData.stack fun α => (hY2 α).toStructuralData :=
    congrArg StructuralData.stack (funext fun α => ProfileTransport.castProfile_toGradedFamily (hBoundedStepEq α) (hY2 α))
  rw [hpi] at hFinalBound
  refine le_mono_error2 hFinalBound ?_
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    haveI := H.nonempty
    infer_instance
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hDigitTwoNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := Real.rpow_nonneg hTNonneg _
  have hDigitThreeNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := Real.rpow_nonneg hTNonneg _
  have hDigitTwoLeThree : PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 3 := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hThousandLePow : (1000 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
    have a1 : Θ ^ 2 ≤ Θ ^ 20 := pow_le_pow_right₀ hThetaOne (by norm_num)
    have a2 : (1000 : ℝ) ≤ Θ ^ 20 := by nlinarith
    exact le_trans a2 (le_trans hThetaTwentyLe (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)))
  have hDigitThreeNine : 1000 * PrimePowerApproximation.lowDigitSum sc 3 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.lowDigitSum
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
      rw [← Real.rpow_add hTPos]
      norm_num
    rw [hsplit, mul_comm (1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hThousandLePow (Real.rpow_nonneg hTNonneg _)
  have hBlockNonneg : 0 ≤ Condition := by rw [H.hBlockEq3]; exact Real.rpow_nonneg hTNonneg _
  have hBlockLeSq : Condition ≤ sc.T ^ 2 := by
    rw [H.hBlockEq3]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
  have hKBoundLe : hKBound6 ((sc.T ^ 9)⁻¹) Condition ≤ 2 * (sc.T ^ 2)⁻¹ :=
    ShearCarryComparison.aux_error_le_two_inv_sq hHundredLeT (by positivity) le_rfl hBlockNonneg hBlockLeSq
  have hKBoundNonneg : 0 ≤ hKBound6 ((sc.T ^ 9)⁻¹) Condition := Real.sqrt_nonneg _
  have hConstLeT : const2 ≤ sc.T := by
    refine le_trans H.hConstBound7 ?_
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hTInvLeDigit : sc.T⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hκ : const2 * hKBound6 ((sc.T ^ 9)⁻¹) Condition ≤ 2 * PrimePowerApproximation.lowDigitSum sc 3 := by
    calc const2 * hKBound6 ((sc.T ^ 9)⁻¹) Condition ≤ sc.T * (2 * (sc.T ^ 2)⁻¹) := mul_le_mul hConstLeT hKBoundLe hKBoundNonneg hTNonneg
      _ = 2 * sc.T⁻¹ := by field_simp
      _ ≤ 2 * PrimePowerApproximation.lowDigitSum sc 3 := by linarith
  rw [ProfileTransport.sqrt_sum_const_sq (by positivity), ProfileTransport.sqrt_sum_const_sq (by positivity)]
  set s := Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
  have f1 : em ≤ em * s := le_mul_of_one_le_right H.hEmNonneg hs
  have f2 : PrimePowerApproximation.lowDigitSum sc 3 ≤ PrimePowerApproximation.lowDigitSum sc 3 * s := le_mul_of_one_le_right hDigitThreeNonneg hs
  have hDigitTwoMul : PrimePowerApproximation.lowDigitSum sc 2 * s ≤ PrimePowerApproximation.lowDigitSum sc 3 * s := mul_le_mul_of_nonneg_right hDigitTwoLeThree (by linarith)
  have hDigitNineMul : 1000 * PrimePowerApproximation.lowDigitSum sc 3 * s ≤ PrimePowerApproximation.lowDigitSum sc 9 * s := mul_le_mul_of_nonneg_right hDigitThreeNine (by linarith)
  have hDeltaSNonneg : 0 ≤ δ₁ * s := mul_nonneg H.hDeltaOneNonneg2 (by linarith)
  push_cast
  nlinarith
end ZetaTheory.DefectVanishesOn.RescaledModulusStage
