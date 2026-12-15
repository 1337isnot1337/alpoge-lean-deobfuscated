/- Reading edition
Defines a coarsened scale configuration with quadrupled threshold and shows that a
vanishing-weight family transfers to it, together with a larger modulus Q2 admitting its
own nonempty family.
-/

module

public import P.Zeta.P.ProductCompatibilityRescaling
public import P.ZeroEstimates.V.VanishingWeightsWithWiderScale
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.Zeta.C.CalibrationAndRescalingExistence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProductCompatibleRescaling.CoarsenedPushforwardFamily

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def quadrupleScale (sc : InfiniteDepthScaling) (k : ℕ) (hG : 4 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2.trans (by linarith [sc.hundred_le_T])
  hundred_le_T := by linarith [sc.hundred_le_T]
  threshold_le_half := hG
  tPowInvPos := by have := sc.hundred_le_T; positivity
  power_bound := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.hundred_le_T]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  tauPos := sc.tauPos
  tauBound2 := by
    have hT : 0 < sc.T := by linarith [sc.hundred_le_T]
    refine sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  lambdaLe := by
    have he0 := sc.tPowInvPos
    have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half, sc.hundred_le_T]
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by have := sc.hundred_le_T; positivity
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 20) sc.lambdaLe
    exact div_le_div_of_nonneg_left hGNonneg he0 (by linarith)

theorem exists_pushforward_combination_family (hS : BandApproximantExists) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (s : InfiniteDepthScaling) (g : ExtendedGridPoint) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      ProductCompatibility c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 → ∀ J : w.VanishingWeights s Q a,
        ∃ (hG : 4 * s.T ≤ s.G) (he : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹),
          (∃ J' : w.VanishingWeights (quadrupleScale s k hG he) Q a, J'.Y = J.Y) ∧
          ∃ (Q₂ : ℕ) (_ : NeZero Q₂), 4 * (Q : ℝ) ≤ s.τ * Q₂ ∧ Real.log Q₂ ≤ 2 * s.T ∧
            Nonempty (w.VanishingWeights (quadrupleScale s k hG he) Q₂ a) := by
  obtain ⟨cH, hH⟩ := exists_vanishing_weights_wide hS
  refine ⟨2 * cH * (2 * k + 3) + 4 * k + 40, ?_⟩
  intro w s g q₀ l L m a q _ hLevelSet Q _ hQ hQAux J
  set C := 2 * cH * (2 * k + 3) + 4 * k + 40 with hC
  obtain ⟨⟨⟨he, hLevelAux⟩, hW⟩, hG, -, -, -, -, -, -, -, hon, -, -, -⟩ := hLevelSet
  have hT := s.hundred_le_T
  have hOneLeT2 : (1 : ℝ) ≤ s.T := by linarith
  have hTPos : 0 < s.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT2).trans hW.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT2
  have hTLeBetaMulT : s.T ≤ g.β * s.T := le_mul_of_one_le_left hTPos.le hβ
  have hFourTLeTSq : 4 * s.T ≤ s.T ^ 2 := by nlinarith
  have hFourTPowLeTDoublePow : ∀ j : ℕ, (4 * s.T) ^ j ≤ s.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hFourTLeTSq j
  have hFourTLeG : 4 * s.T ≤ s.G := by
    calc 4 * s.T ≤ s.T ^ 2 := hFourTLeTSq
      _ ≤ (g.β * s.T) ^ 2 := pow_le_pow_left₀ hTPos.le hTLeBetaMulT 2
      _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ hOneLeBetaT (by omega)
      _ ≤ s.G := hG
  have hA : 4 * (4 * s.T) ^ (k + 1) ≤ s.T ^ C := by
    calc 4 * (4 * s.T) ^ (k + 1) ≤ s.T * s.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (hFourTPowLeTDoublePow _) (by positivity) hTPos.le
      _ = s.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ s.T ^ C := pow_le_pow_right₀ hOneLeT2 (by omega)
  have hpos : 0 < 4 * (4 * s.T) ^ (k + 1) := by positivity
  have hFourELeInvFourTPow : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹ := by
    have h1 : (s.T ^ C)⁻¹ ≤ (4 * (4 * s.T) ^ (k + 1))⁻¹ := inv_anti₀ hpos hA
    have h2 : 4 * (4 * (4 * s.T) ^ (k + 1))⁻¹ = ((4 * s.T) ^ (k + 1))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    linarith
  refine ⟨hFourTLeG, hFourELeInvFourTPow, ?_, ?_⟩
  · exact ZeroEstimates.Setup2.VanishingWeights.of_le_params w J (sc' := quadrupleScale s k hFourTLeG hFourELeInvFourTPow) rfl rfl rfl rfl (by show s.T ≤ 4 * s.T; linarith)
      (by show s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹; linarith [s.tPowInvPos]) le_rfl le_rfl J.hat
  have hOddMulCHLeC : (2 * (k + 1) + 1) * cH ≤ C := by
    have e1 : (2 * (k + 1) + 1) * cH = cH * (2 * k + 3) := by ring
    have e2 : 2 * cH * (2 * k + 3) = 2 * (cH * (2 * k + 3)) := by ring
    rw [e1, hC, e2]
    generalize cH * (2 * k + 3) = x
    omega
  have hDoubleMulCHLeC : 2 * ((k + 1) * cH) ≤ C := by
    have hDoubleMulAddCHEq : 2 * ((k + 1) * cH) + cH = (2 * (k + 1) + 1) * cH := by ring
    omega
  have hCMulLogBetaTLeT : (C : ℝ) * Real.log (g.β * s.T) ≤ s.T := by
    have hBetaTPowPos : 0 < (g.β * s.T) ^ C := pow_pos (by linarith) C
    have h1 : Real.log ((g.β * s.T) ^ C) ≤ Real.log s.Y :=
      Real.log_le_log hBetaTPowPos (hW.2.2.2.1.trans s.lo_le_Y)
    rw [Real.log_pow] at h1
    linarith [s.log_Y_le_T]
  have hLogBetaTNonneg : 0 ≤ Real.log (g.β * s.T) := Real.log_nonneg hOneLeBetaT
  have hLogBetaLeLogBetaT : Real.log g.β ≤ Real.log (g.β * s.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) hOneLeT2)
  have hLogBetaNonneg : 0 ≤ Real.log g.β := Real.log_nonneg hβ
  have hTwentyLogLeCLog : (20 : ℝ) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20 ≤ C by omega)) hLogBetaTNonneg
  have hScaledLogLeCLog : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; push_cast; linarith) hLogBetaTNonneg
  have hFourTLeFourTPow : 4 * s.T ≤ (4 * s.T) ^ (k + 1) := le_self_pow₀ (by linarith) (by omega)
  have hLogFourTLeTwiceLogBetaT : Real.log (4 * s.T) ≤ 2 * Real.log (g.β * s.T) := by
    calc Real.log (4 * s.T) ≤ Real.log (s.T ^ 2) := Real.log_le_log (by positivity) hFourTLeTSq
      _ = 2 * Real.log s.T := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.log (g.β * s.T) := by linarith [Real.log_le_log hTPos hTLeBetaMulT]
  have hLogBetaFourTPowBound : Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (g.β * s.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  set qBetaFactor : ℝ := 4 * Q * g.β with hM1
  set M2 : ℝ := s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH with hM2
  have hOneLeQBetaFactor : 1 ≤ qBetaFactor := by rw [hM1]; nlinarith
  have hLogQBetaFactorBound : Real.log qBetaFactor ≤ 3 * s.T / 2 := by
    rw [hM1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    linarith
  have hLogMTwoBound : Real.log M2 ≤ 3 * s.T / 2 := by
    have hYPos : 0 < s.Y := by linarith [s.seven_le_Y]
    rw [hM2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (cH : ℝ) * ((2 * k + 3) * Real.log (g.β * s.T)) :=
      mul_le_mul_of_nonneg_left hLogBetaFourTPowBound (Nat.cast_nonneg _)
    have h2 := s.depthBound2
    nlinarith
  set M : ℝ := max qBetaFactor M2 with hM
  have hOneLeM : 1 ≤ M := hOneLeQBetaFactor.trans (le_max_left _ _)
  have hLogMBound : Real.log M ≤ 3 * s.T / 2 := by
    rcases le_total qBetaFactor M2 with h | h
    · rw [hM, max_eq_right h]; exact hLogMTwoBound
    · rw [hM, max_eq_left h]; exact hLogQBetaFactorBound
  have hCeilMPos : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  haveI : NeZero ⌈M⌉₊ := ⟨hCeilMPos.ne'⟩
  have hMLeCeil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hCeilLeTwoM : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hLogCeilMLeTwoT : Real.log (⌈M⌉₊ : ℝ) ≤ 2 * s.T := by
    have h1 := Real.log_le_log (by positivity) hCeilLeTwoM
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  refine ⟨⌈M⌉₊, inferInstance, ?_, hLogCeilMLeTwoT, ?_⟩
  · have h1 : qBetaFactor ≤ (⌈M⌉₊ : ℝ) := (le_max_left _ _).trans hMLeCeil
    have hOneLeTauMulBeta : 1 ≤ s.τ * g.β := by
      have := mul_le_mul_of_nonneg_right hLevelAux (by linarith : (0 : ℝ) ≤ g.β)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    calc 4 * (Q : ℝ) ≤ 4 * Q * (s.τ * g.β) := le_mul_of_one_le_right (by positivity) hOneLeTauMulBeta
      _ = s.τ * qBetaFactor := by rw [hM1]; ring
      _ ≤ s.τ * ⌈M⌉₊ := mul_le_mul_of_nonneg_left h1 s.tauPos.le
  · have hNestedPowLe : ((4 * s.T) ^ (k + 1)) ^ cH ≤ s.T ^ C := by
      rw [← pow_mul]; exact (hFourTPowLeTDoublePow _).trans (pow_le_pow_right₀ hOneLeT2 hDoubleMulCHLeC)
    have hb : (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (g.β * s.T) ^ C := by
      calc (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ ((g.β * s.T) ^ (2 * (k + 1) + 1)) ^ cH := by
            apply pow_le_pow_left₀ (by positivity)
            calc g.β * (4 * s.T) ^ (k + 1) ≤ g.β * s.T ^ (2 * (k + 1)) :=
                  mul_le_mul_of_nonneg_left (hFourTPowLeTDoublePow _) (by linarith)
              _ ≤ g.β ^ (2 * (k + 1) + 1) * s.T ^ (2 * (k + 1) + 1) :=
                  mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ hOneLeT2 (by omega)) (by positivity)
                    (by positivity)
              _ = (g.β * s.T) ^ (2 * (k + 1) + 1) := (mul_pow _ _ _).symm
        _ = (g.β * s.T) ^ ((2 * (k + 1) + 1) * cH) := by rw [← pow_mul]
        _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ hOneLeBetaT hOddMulCHLeC
    have he1 : s.e ≤ 1 := s.power_bound.trans (by rw [div_le_one hTPos]; exact hOneLeT2)
    have hτ : s.τ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := by
      have h1 : s.e / s.T ≤ s.e := div_le_self s.tPowInvPos.le hOneLeT2
      have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
        pow_le_of_le_one (div_nonneg s.tPowInvPos.le hTPos.le) (h1.trans he1) (by norm_num)
      have h3 : (s.T ^ C)⁻¹ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) hNestedPowLe
      exact s.tauBound2.trans (h2.trans (h1.trans (he.trans h3)))
    have hCeilMLeExpFourT : (⌈M⌉₊ : ℝ) ≤ Real.exp (4 * s.T) := by
      rw [← Real.exp_log (by exact_mod_cast hCeilMPos : (0 : ℝ) < ⌈M⌉₊)]
      exact Real.exp_le_exp.2 (by linarith)
    have hQb : s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans hMLeCeil
    have hFourTPowCondition : GridParameters cH s g ((4 * s.T) ^ (k + 1)) :=
      wideScale_of_larger_T hW ((by linarith : s.T ≤ 4 * s.T).trans hFourTLeFourTPow) hNestedPowLe hb
    exact hH w (quadrupleScale s k hFourTLeG hFourELeInvFourTPow) g ((4 * s.T) ^ (k + 1)) hFourTLeFourTPow le_rfl hFourTPowCondition (hb.trans hG) hτ hLevelAux a ⌈M⌉₊
      J.toBoundedStep hon J.le_one hQb hCeilMLeExpFourT

end ZetaTheory.ProductCompatibleRescaling.CoarsenedPushforwardFamily
