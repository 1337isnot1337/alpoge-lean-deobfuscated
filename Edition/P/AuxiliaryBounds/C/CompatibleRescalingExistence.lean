/- Reading edition
Shows that whenever balanced witnesses exist and the inverse threshold is below the scale
parameter, some compatible rescaling of the scale data exists.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.B.BalancedWitnessPowerRescaling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_compatible_rescaling (c₂ cF : ℕ) (hc₂ : 1 ≤ c₂) : ∃ c₀ : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    w.HasBalancedWitness c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : InfiniteDepthScaling, IsCompatibleRescaling w sc sc₂ g c₂ cF := by
  obtain ⟨c, hc⟩ := exists_balanced_witness_pow_rescale L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  refine ⟨c, fun w sc g hR hη => ?_⟩
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, hScaleProp, hParamProp, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have hOneLeT : (1 : ℝ) ≤ sc'.T := by linarith [sc'.hundred_le_T]
  have hTPos2 : 0 < sc'.T := by linarith
  have hTPowMono : ∀ {a b : ℕ}, a ≤ b → sc'.T ^ a ≤ sc'.T ^ b := fun h => pow_le_pow_right₀ hOneLeT h
  have hinv : ∀ {a b : ℕ}, a ≤ b → (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    fun h => inv_anti₀ (by positivity) (hTPowMono h)
  have hGNonneg2 : 0 ≤ sc'.G := by linarith [sc'.threshold_le_half]
  have hTPowLeBeta : sc'.T ^ (4 * c₂ + 54 + cF) ≤ g.β := hR'.2.1.2.2.1
  obtain ⟨⟨-, -, h3, h4, h5, hDepthExpLower, h7, hAuxBound⟩, hScaleCond, hcLarge⟩ :=
    Setup2.HasWitnessAtScale.mono_exponent w hR'.2 hOneLeT (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, ⟨hK, hExpBound, -⟩⟩ := hR.1
  let sc₂ : InfiniteDepthScaling :=
    { sc' with
      e := (sc'.T ^ c₂)⁻¹
      tPowInvPos := by positivity
      power_bound := by
        rw [one_div]
        simpa using hinv (a := 1) (b := c₂) hc₂
      tLe := by
        calc sc'.τ ≤ (sc'.T ^ (4 * c₂ + 54 + cF))⁻¹ := hParamProp
          _ ≤ (sc'.T ^ ((c₂ + 1) * 4))⁻¹ := hinv (by omega)
          _ = ((sc'.T ^ c₂)⁻¹ / sc'.T) ^ 4 := by
            rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      card_le2 := by
        refine le_trans ?_ sc'.card_le2
        refine pow_le_pow_left₀ (div_nonneg hGNonneg2 (by positivity)) ?_ 20
        exact div_le_div_of_nonneg_left hGNonneg2 sc'.tPowInvPos (he ▸ hinv (by omega)) }
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT2
  have hLogTLeT : Real.log sc.T ≤ sc.T := (Real.log_le_sub_one_of_pos hTPos).trans (by linarith)
  have hEtaPos := g.eta_pos
  have hErrLe := g.etaLe2
  have hInvEtaLeT : g.η⁻¹ ≤ sc.T := (inv_le_comm₀ hTPos hEtaPos).1 hη
  have hm1 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) < Real.log sc.T / g.η + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hLogTNonneg hEtaPos.le)
  have hLogTDivEtaLe : Real.log sc.T / g.η ≤ sc.T * sc.T := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hLogTLeT hInvEtaLeT (inv_nonneg.2 hEtaPos.le) hTPos.le
  have hKDef : ((extendedGrid g sc.T).K : ℝ) = (g.K : ℝ) + (⌈Real.log sc.T / g.η⌉₊ : ℝ) := by
    simp [extendedGrid]
  have hTCubeLe : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ hOneLeT2 (by norm_num)
  have hKLeT : ((extendedGrid g sc.T).K : ℝ) ≤ sc'.T := by
    rw [hKDef, hT]
    have : sc.T + sc.T * sc.T + 1 ≤ sc.T ^ 3 := by nlinarith
    linarith
  have hExpKLeT : Real.exp ((extendedGrid g sc.T).K * (extendedGrid g sc.T).η) ≤ sc'.T := by
    have hEtaEq : (extendedGrid g sc.T).η = g.η := rfl
    rw [hKDef, hEtaEq, hT, add_mul, Real.exp_add]
    have hCeilMulEtaLe : (⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η ≤ Real.log sc.T + g.η := by
      have := mul_le_mul_of_nonneg_right hm1.le hEtaPos.le
      rwa [add_mul, div_mul_cancel₀ _ hEtaPos.ne', one_mul] at this
    have hE : Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ 3 * sc.T := by
      calc Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ Real.exp (Real.log sc.T + g.η) :=
            Real.exp_le_exp.2 hCeilMulEtaLe
        _ = sc.T * Real.exp g.η := by rw [Real.exp_add, Real.exp_log hTPos]
        _ ≤ sc.T * 3 := by
            gcongr
            calc Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
              _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ = 3 * sc.T := by ring
    calc Real.exp (g.K * g.η) * Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ sc.T * (3 * sc.T) :=
          mul_le_mul hExpBound hE (Real.exp_pos _).le hTPos.le
      _ ≤ sc.T ^ 3 := by nlinarith
      _ ≤ sc.T ^ 30 := hTCubeLe
  have hUpdatedCond : GridSizeBounds c₂ sc₂ (extendedGrid g sc.T) sc₂.T := ⟨hKLeT, hExpKLeT, h3, h4, h5, hDepthExpLower, h7, hAuxBound⟩
  have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half]
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hOneLeBetaT : 1 ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, hScaleProp, hParamProp.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (hTPowMono (by omega)) hGNonneg).trans hG,
    (pow_le_pow_right₀ hOneLeBetaT (by omega)).trans hFG, ?_⟩
  exact ⟨⟨⟨le_rfl, hScaleProp⟩, hUpdatedCond⟩, hUpdatedCond, hScaleCond, hcLarge⟩

end ZeroEstimates.Field.Quantitative2.LowerBound
