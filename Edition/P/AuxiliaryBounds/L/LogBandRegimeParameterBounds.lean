/- Reading edition
Unpacks the regime parameter hypotheses into explicit numeric inequalities relating m, ℓ,
S, G and the dyadic scale 2ʰ, and combines them into polynomial and square root error
budgets.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ZeroEstimates.LogBandWindow

theorem admissibleModulus_mono {κ integerShift : ℕ} {ω : PrimeWeights2} {m : ℕ} {ℓ S wd : ℝ} {q : ℕ} (hS : 1 ≤ S)
    (hw : 1 ≤ wd) (hm : 1 ≤ (m : ℝ)) (hκ : integerShift ≤ κ) (h : IsAdmissibleModulus κ ω m ℓ S wd 1 q) :
    IsAdmissibleModulus integerShift ω m ℓ S wd 1 q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun P hP => le_trans ?_ (h1 P hP), h2⟩
  have hOneLeMSq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le hOneLeMSq hw
  have hx : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hκ) (by positivity)

theorem regime_basic_bounds2 {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    1 ≤ S ∧ 1 ≤ wd ∧ (1 : ℝ) ≤ m ∧ 1 ≤ 200 * ℓ ∧ (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((m : ℝ) ^ 30)⁻¹ ≤ 1 ∧
      10 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ≤ S ^ 3 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ G → (x + S ^ 31) ^ 2 ≤ ω.Λ) ∧
      ∀ q : ℕ, IsAdmissibleModulus κ ω m ℓ S wd 1 q → Real.log q ≤ (m : ℝ) * ℓ ^ 2 ∧ 0 ≤ Real.log q ∧ Real.log q ≤ S ∧
        ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
  have hmLarge : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hmLarge
  have hm0 : (0 : ℝ) < m := by linarith
  have hMPowFortyKappaLeS : (m : ℝ) ^ (40 * κ) ≤ S := hR.hMPowLe3
  have hMPowLeS : ∀ j ≤ 40 * κ, (m : ℝ) ^ j ≤ S := fun j hj => le_trans (pow_le_pow_right₀ hm hj) hMPowFortyKappaLeS
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm) hMPowFortyKappaLeS
  have hThreeLeW : 1 ≤ g.levelScale2 L := by
    unfold ExtendedGridPoint.levelScale2
    exact Real.one_le_exp (by have := g.eta_pos; positivity)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hThreeLeW)) hR.hSPowLeBeta2
  have hGridLowerBound : 1 ≤ g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2
    exact one_le_mul_of_one_le_of_one_le hβ hThreeLeW
  have hVarPos : 1 ≤ wd := le_trans (one_le_mul_of_one_le_of_one_le hGridLowerBound (one_le_pow₀ hm)) hR.hLowerLe
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hVarPos
  have hA : ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 := by
    push_cast
    exact hR.hCastBound3
  have hFactorPos6 : 0 ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have hMPowTwelvePos : 0 < (m : ℝ) ^ 12 := by positivity
  have hFortyMulPowLeThirteen : 40 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
    have e : (m : ℝ) ^ 13 = m * m ^ 12 := by ring
    rw [e]
    nlinarith
  have hMPowThirteenLeS : (m : ℝ) ^ 13 ≤ S := hMPowLeS 13 (by omega)
  have hA2 : ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ hFactorPos6 hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hOneLeTwoHundredEll : 1 ≤ 200 * ℓ := by linarith [hR.hBaseBound9]
  refine ⟨hS1, hVarPos, hm, hOneLeTwoHundredEll, by nlinarith, ?_, inv_le_one_of_one_le₀ (one_le_pow₀ hm), ?_, ?_, ?_⟩
  · have hEightLeMPowTwentyFour : (8 : ℝ) ≤ (m : ℝ) ^ 24 := le_trans (by linarith) (le_self_pow₀ hm (by norm_num))
    have hTwoPowMulInvLeHalf : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have e : (m : ℝ) ^ 30 = (m : ℝ) ^ 6 * (m : ℝ) ^ 24 := by ring
      have hMPowSixPos : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
      rw [e]
      nlinarith
    have hS' : 1 / S ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [hR.growth_scale.1])
    linarith
  · have hSLeCube : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
    nlinarith
  · intro x hx0 hXBound
    obtain ⟨hHundredLe, hSPowLeG2, -, hThousand⟩ := hR.growth_scale
    have hSPowThirtyOneLeG : S ^ 31 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hSPowLeG2
    have hSLeG : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) hSPowLeG2
    have hFourLeG : 4 ≤ G := by linarith
    have hSPow2 : 0 ≤ S ^ 31 := by positivity
    calc (x + S ^ 31) ^ 2 ≤ (2 * G) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * G ^ 2 := by ring
      _ ≤ G ^ 3 := by nlinarith [sq_nonneg G]
      _ ≤ G ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ ω.Λ := hThousand
  · intro q hq
    obtain ⟨h1, h2⟩ := hq
    have hEllNonneg : 0 ≤ ℓ := by linarith [hR.hBaseBound9]
    have hEllLeM : ℓ ≤ m := by
      have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ hOneLeTwoHundredEll (by omega)
      linarith [hR.hEllSqBound]
    have hMEllSqLeS : (m : ℝ) * ℓ ^ 2 ≤ S := by
      have h3 : (m : ℝ) ^ 3 ≤ S := hMPowLeS 3 (by omega)
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hEllNonneg hEllLeM 2
      have e : (m : ℝ) ^ 3 = m * m ^ 2 := by ring
      nlinarith
    refine ⟨h2, Real.log_natCast_nonneg q, le_trans h2 hMEllSqLeS, fun P hP => ?_⟩
    have hb : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS1
    have hFourSLeScaledS : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
    have hPowBound31 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
      calc 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
            rw [mul_pow]
            have : (4 : ℝ) ≤ 4 ^ 20 := by norm_num
            nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 20]
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) hFourSLeScaledS 20
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := pow_le_pow_right₀ hb (by omega)
    have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ 1 := by positivity
    calc 4 * (P : ℝ) ^ 1 * S ^ 20 = (P : ℝ) ^ 1 * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ 1 * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := mul_le_mul_of_nonneg_left hPowBound31 hP0
      _ ≤ q := h1 P hP

theorem regime_parameter_bounds {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    (10 : ℝ) ^ 6 ≤ m ∧ 0 ≤ ℓ ∧ 200 * ℓ ≤ m ∧ 1 ≤ 200 * ℓ ∧ (m : ℝ) ^ 6 ≤ ((2 ^ h : ℕ) : ℝ) ∧
      ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 ∧ (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 2 * wd ∧
      (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G ∧ S ^ 31 ≤ (m : ℝ) ^ 2 * wd ∧ 0 < g.η ∧
      g.η ≤ ((m : ℝ) ^ 40)⁻¹ ∧ (m : ℝ) ^ 30 ≤ S ∧ 1 ≤ S := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.hBaseBound9
  have hOneLeEll2 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hEllLeM : 200 * ℓ ≤ m := le_trans (le_self_pow₀ hOneLeEll2 (by omega)) hR.hEllSqBound
  have hCastTwoPow : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.hMPowLe3
  have hThreeLeW : 1 ≤ g.levelScale2 L := by
    unfold ExtendedGridPoint.levelScale2
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le)
  have hβ : S ^ 31 ≤ g.β := by
    calc S ^ 31 ≤ S ^ κ := pow_le_pow_right₀ hS1 hκ
      _ ≤ (S * g.levelScale2 L) ^ κ := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hThreeLeW
      _ ≤ g.β := hR.hSPowLeBeta2
  have hSPow2 : 1 ≤ S ^ 31 := one_le_pow₀ hS1
  have hGridLowerBound : S ^ 31 ≤ g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2
    exact le_trans hβ (le_mul_of_one_le_right g.beta_pos.le hThreeLeW)
  have hOneLeMPow : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
  have hVarPos : S ^ 31 * (m : ℝ) ^ (40 * κ + 2) ≤ wd :=
    le_trans (mul_le_mul_of_nonneg_right hGridLowerBound (by positivity)) hR.hLowerLe
  have hOneLeMSq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hWdNonneg : 0 ≤ wd := le_trans (by positivity) hVarPos
  have hwa : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left hWdNonneg hOneLeMSq
  refine ⟨hm, by linarith, hEllLeM, hOneLeEll2, ?_, ?_, ?_, hR.hPowFourLe, ?_, g.eta_pos, hR.etaLe2, ?_, hS1⟩
  · rw [hCastTwoPow]; exact hR.hAOne8
  · rw [hCastTwoPow]; exact hR.hCastBound3
  · calc (m : ℝ) ^ 5 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
      _ ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_left (by positivity) hSPow2
      _ ≤ wd := hVarPos
      _ ≤ _ := hwa
  · calc S ^ 31 ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_right (by positivity) hOneLeMPow
      _ ≤ wd := hVarPos
      _ ≤ _ := hwa
  · exact le_trans (pow_le_pow_right₀ hm1 (by omega)) hR.hMPowLe3

theorem poly_error_budget_le {m A η c s e ℓ : ℝ} (hm : 10 ^ 6 ≤ m) (hMPowLeA : m ^ 6 ≤ A) (hALe11 : A ≤ 2 * m ^ 6)
    (hEtaNonneg9 : 0 ≤ η) (hη : η * m ^ 40 ≤ 1) (hc0 : 0 ≤ c) (hc : c * m ^ 30 = 1) (hs : s ≤ c)
    (he : e ≤ c) (hEllNonneg : 0 ≤ ℓ) (hℓ : ℓ ≤ m) :
    (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 ≤ A ^ 2 := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hm0 : 0 ≤ m := by linarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hm1) hMPowLeA
  have hFactorPos6 : 0 ≤ A := by linarith
  have hMFourPos : 0 ≤ m ^ 4 := by positivity
  have hSixMPowFourLeA : 6 * m ^ 4 ≤ A := by
    have hOneLeMSq : 6 ≤ m ^ 2 := by nlinarith
    calc 6 * m ^ 4 ≤ m ^ 2 * m ^ 4 := by nlinarith
      _ = m ^ 6 := by ring
      _ ≤ A := hMPowLeA
  have t1 : 2 * A * m ^ 4 ≤ A ^ 2 / 3 := by nlinarith [mul_le_mul_of_nonneg_left hSixMPowFourLeA hFactorPos6]
  have hTwelveLeMPowThirtySix : 12 ≤ m ^ 36 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have hEtaMulLe5 : η * m ^ 4 * 12 ≤ 1 := by
    have h1 : η * m ^ 4 * 12 ≤ η * m ^ 4 * m ^ 36 := mul_le_mul_of_nonneg_left hTwelveLeMPowThirtySix (by positivity)
    have h2 : η * m ^ 4 * m ^ 36 = η * m ^ 40 := by ring
    linarith
  have t2 : 4 * A ^ 2 * η * m ^ 4 ≤ A ^ 2 / 3 := by
    have hA2 : 0 ≤ A ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hEtaMulLe5 hA2]
  have hsum : A * c + s + e ≤ 3 * (A * c) := by
    have : c ≤ A * c := le_mul_of_one_le_left hc0 hA1
    linarith
  have hEllLeM : ℓ * m ^ 4 ≤ m ^ 5 := by
    calc ℓ * m ^ 4 ≤ m * m ^ 4 := mul_le_mul_of_nonneg_right hℓ hMFourPos
      _ = m ^ 5 := by ring
  have hACubeLeEightMPowEighteen : A ^ 3 ≤ 8 * m ^ 18 := by
    calc A ^ 3 ≤ (2 * m ^ 6) ^ 3 := pow_le_pow_left₀ hFactorPos6 hALe11 3
      _ = 8 * m ^ 18 := by ring
  have hMillionLeMPowSeven : 10 ^ 6 ≤ m ^ 7 := le_trans hm (le_self_pow₀ hm1 (by norm_num))
  have hScaledCMulPowLeOne : c * m ^ 23 * 10 ^ 6 ≤ 1 := by
    have h1 : c * m ^ 23 * 10 ^ 6 ≤ c * m ^ 23 * m ^ 7 := mul_le_mul_of_nonneg_left hMillionLeMPowSeven (by positivity)
    have h2 : c * m ^ 23 * m ^ 7 = c * m ^ 30 := by ring
    linarith
  have hPowBound31 : A ^ 3 * c * m ^ 5 ≤ 8 * (c * m ^ 23) := by
    calc A ^ 3 * c * m ^ 5 ≤ 8 * m ^ 18 * c * m ^ 5 := by gcongr
      _ = 8 * (c * m ^ 23) := by ring
  have hMainBound10 : 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 ≤ A ^ 2 / 3 := by
    have hScaledASqSqNonneg : 0 ≤ 10 ^ 4 * (A * A) ^ 2 := by positivity
    have hEllScale : 0 ≤ ℓ * m ^ 4 := by positivity
    calc 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4
        = 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * (ℓ * m ^ 4) := by ring
      _ ≤ 10 ^ 4 * (A * A) ^ 2 * (3 * (A * c)) * m ^ 5 := by gcongr
      _ = 3 * 10 ^ 4 * A ^ 2 * (A ^ 3 * c * m ^ 5) := by ring
      _ ≤ 3 * 10 ^ 4 * A ^ 2 * (8 * (c * m ^ 23)) := by gcongr
      _ ≤ A ^ 2 / 3 := by nlinarith [sq_nonneg A]
  have e1 : (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 =
      2 * A * m ^ 4 + 4 * A ^ 2 * η * m ^ 4 + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 := by ring
  rw [e1]
  linarith

theorem regime_growth_le_G {κ integerShift : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (hKappaLe15 : integerShift ≤ κ) {U : ℝ} (hUNonneg2 : 0 ≤ U)
    (hU : U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η)) :
    0 ≤ (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ integerShift ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ integerShift) ≤ G := by
  obtain ⟨hm, hEllNonneg, hEllLeM, hOneLeEll2, hMPowLeA, hALe11, hAuxBound22, hG, -, -, -, -, -⟩ := regime_parameter_bounds hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hFactorPos6 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) hAuxBound22
  have hScaledEllPowNonneg : (0 : ℝ) ≤ (200 * ℓ) ^ integerShift := by positivity
  have hC : (200 * ℓ) ^ integerShift ≤ (m : ℝ) := le_trans (pow_le_pow_right₀ hOneLeEll2 hKappaLe15) hR.hEllSqBound
  have hExpEtaLeThree : Real.exp g.η ≤ 3 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans g.etaLe2 (by norm_num))
    have h2 := Real.exp_one_lt_d9
    linarith
  have hU' : U ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
    calc U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := hU
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * 3) := by gcongr
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
          apply mul_le_mul_of_nonneg_left _ hFactorPos6
          nlinarith
  have hEllLeM4 : ℓ ≤ (m : ℝ) := by linarith
  have hMEllSq : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hEllNonneg hEllLeM4 2
    nlinarith
  have hMEllSqNonneg : (0 : ℝ) ≤ (m : ℝ) * ℓ ^ 2 := by positivity
  refine ⟨add_nonneg (mul_nonneg hMEllSqNonneg (by linarith)) (mul_nonneg (mul_nonneg hFactorPos6 (by linarith)) hScaledEllPowNonneg), ?_⟩
  have hPowSq : ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul hALe11 hALe11 hFactorPos6 (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hMPowNineLeFifteen : (m : ℝ) ^ 9 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h13 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have hMPowFifteenLeWdCube : (m : ℝ) ^ 15 ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := by
    calc (m : ℝ) ^ 15 = ((m : ℝ) ^ 5) ^ 3 := by ring
      _ ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := pow_le_pow_left₀ (by positivity) hAuxBound22 3
  have hMEllSqMulSumLe : (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) ≤
      (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) + 2 * ((m : ℝ) ^ 2 * wd)) :=
    mul_le_mul hMEllSq (by linarith) (by linarith) (by positivity)
  have hTwoPowMulWdEllPowLe : ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ integerShift ≤
      ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  calc ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ integerShift)
      ≤ ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) +
          2 * ((m : ℝ) ^ 2 * wd)) + ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ)) := by
        gcongr
    _ = 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * ((2 ^ h : ℕ) : ℝ) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by ring
    _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (4 * (m : ℝ) ^ 12) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (2 * (m : ℝ) ^ 6) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (4 * (m : ℝ) ^ 12) := by gcongr
    _ = 16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) + 4 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 9) +
          16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 13) := by ring
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) := by
        have hMulLeftBound := mul_le_mul_of_nonneg_left hMPowNineLeFifteen ha0
        have hMulLeftThirteen := mul_le_mul_of_nonneg_left h13 ha0
        linarith
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3) := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have : 0 ≤ ((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3 := by positivity
        nlinarith
    _ ≤ G := hG

theorem regime_sum_le_power {κ integerShift : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (hKappaLe15 : integerShift ≤ κ) {t : ℝ}
    (ht : t ≤ 4 * ((m : ℝ) ^ 2 * wd)) :
    ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) +
        ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ integerShift)) + S ^ 31 ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3) := by
  obtain ⟨hm, hEllNonneg, hEllLeM, hOneLeEll2, hMPowLeA, -, hAuxBound22, -, hAuxBound, -, -, -, -⟩ := regime_parameter_bounds hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) hAuxBound22
  have hA1 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := le_trans (one_le_pow₀ hm1) hMPowLeA
  have hFactorPos6 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have hEllLeM4 : ℓ ≤ (m : ℝ) := by linarith
  have hMEllSq : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hEllNonneg hEllLeM4 2
    nlinarith
  have h3 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have hmLarge : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := by
    calc 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by nlinarith
      _ = (m : ℝ) ^ 6 := by ring
  have hTwiceMEllSqLeTwoPow : (m : ℝ) * ℓ ^ 2 * 2 ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have hOneLeScaledEllPow : (1 : ℝ) ≤ (200 * ℓ) ^ integerShift := one_le_pow₀ hOneLeEll2
  have hX : (200 * ℓ) ^ integerShift * (200 * ℓ) ≤ (200 * ℓ) ^ (κ + 3) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hOneLeEll2 (by omega)
  have hScaledEllPowSumLe : 2 + 4 * (200 * ℓ) ^ integerShift ≤ 4 * (200 * ℓ) ^ (κ + 3) := by
    have hEllScale : (40000 : ℝ) ≤ 200 * ℓ := by linarith [hR.hBaseBound9]
    have := mul_le_mul_of_nonneg_left hEllScale (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ integerShift)
    linarith
  have hPowSq : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by nlinarith
  have hTwoPowSqMulWdNonneg : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by positivity
  have t1 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right hTwiceMEllSqLeTwoPow ha0
    have e : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) =
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * 2 * ((m : ℝ) ^ 2 * wd)) := by ring
    rw [e, mul_assoc (((2 ^ h : ℕ) : ℝ)) (((2 ^ h : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left this hFactorPos6
  have t2 : ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ integerShift)) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ integerShift) := by
    have := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ integerShift)
    have hTwoPowSqNonneg : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left this hTwoPowSqNonneg
    nlinarith
  have hMainBound10 : S ^ 31 ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) :=
    le_trans hAuxBound (le_mul_of_one_le_left ha0 hPowSq)
  have hfin := mul_le_mul_of_nonneg_left hScaledEllPowSumLe hTwoPowSqMulWdNonneg
  nlinarith

theorem regime_sqrt_error_le {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) {e₁ : ℝ}
    (he₁ : e₁ ≤ ((m : ℝ) ^ 30)⁻¹) :
    Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η) +
        10 ^ 4 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ^ 2 *
          (((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S + e₁) * ℓ) ≤
      ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by
  obtain ⟨hm, hEllNonneg, hEllLeM, -, hMPowLeA, hALe11, -, -, -, hEtaNonneg9, hη, hScaleEstimate, hS1⟩ := regime_parameter_bounds hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hFactorPos6 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [Real.sqrt_mul_self hFactorPos6]
  have hInvMSqMulTwoPowNonneg : 0 ≤ ((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [← Real.sqrt_sq hInvMSqMulTwoPowNonneg]
  apply Real.sqrt_le_sqrt
  have hMPowThirtyPos : (0 : ℝ) < (m : ℝ) ^ 30 := by positivity
  have hMPowFortyPos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hc : ((m : ℝ) ^ 30)⁻¹ * (m : ℝ) ^ 30 = 1 := inv_mul_cancel₀ hMPowThirtyPos.ne'
  have hEtaMulLe5 : g.η * (m : ℝ) ^ 40 ≤ 1 := by
    calc g.η * (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 40)⁻¹ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hη hMPowFortyPos.le
      _ = 1 := inv_mul_cancel₀ hMPowFortyPos.ne'
  have hs : 1 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hMPowThirtyPos hScaleEstimate
  have hCombinedEstimate := poly_error_budget_le hm hMPowLeA hALe11 hEtaNonneg9.le hEtaMulLe5 (by positivity) hc hs he₁ hEllNonneg
    (by linarith)
  have hMFourPos : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  have hsq : (((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ)) ^ 2 = ((2 ^ h : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    field_simp
  rw [hsq, le_div_iff₀ hMFourPos]
  exact hCombinedEstimate

end ZeroEstimates.LogBandWindow
