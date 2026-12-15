/- Reading edition
Combines power inequalities for large parameters to construct two positive integers
satisfying simultaneous size, separation and logarithmic bounds.
-/

module

public import P.AuxiliaryBounds.B.BandApproximantHypotheses

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.WideScaleEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates


theorem large_power_implies_scale_bounds {T β B τ scaleFactor16 X : ℝ} {ch cS E : ℕ} (hT : 100 ≤ T) (hBetaOne2 : 1 ≤ β) (hB : B = β * T)
    (hτ : β⁻¹ ≤ τ) (hOneLeScale10 : 1 ≤ scaleFactor16) (hE : 41 * ch + 120 * cS + 1759 ≤ E) (hScaledLeX : scaleFactor16 * B ^ E ≤ X) :
    scaleFactor16 * (β * T ^ 3) ^ cS ≤ X ∧ scaleFactor16 * B ^ ch ≤ X ∧
      4 * scaleFactor16 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * X ∧ 10 * scaleFactor16 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * X := by
  have hTPos4 : (0:ℝ) < T := by linarith
  have hOneLeT16 : (1:ℝ) ≤ T := by linarith
  have hScalePos13 : (0:ℝ) < scaleFactor16 := by linarith
  have hTLeB3 : T ≤ B := hB ▸ le_mul_of_one_le_left hTPos4.le hBetaOne2
  have hBetaLeB : β ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) hOneLeT16
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hBPowMono : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => pow_le_pow_right₀ hB1 hab
  have hTPowLeBPow : ∀ a : ℕ, T ^ a ≤ B ^ a := fun a => pow_le_pow_left₀ hTPos4.le hTLeB3 a
  have hm : ∀ a : ℕ, a ≤ E → scaleFactor16 * B ^ a ≤ X := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_left (hBPowMono a E ha) hScalePos13.le) hScaledLeX
  have hXNonneg18 : 0 ≤ X := le_trans (by positivity) hScaledLeX
  refine ⟨?_, hm ch (by omega), ?_, ?_⟩
  · have h3 : β * T ^ 3 ≤ B ^ 3 := by
      rw [hB, mul_pow]
      have : β ≤ β ^ 3 := by
        calc β = β * 1 * 1 := by ring
          _ ≤ β * β * β := by gcongr
          _ = β ^ 3 := by ring
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 : (β * T ^ 3) ^ cS ≤ B ^ (3 * cS) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h3 cS
    exact le_trans (mul_le_mul_of_nonneg_left h4 hScalePos13.le) (hm _ (by omega))
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B ^ (4 * (3 * cS + 30) + 4 + 1) := by
      calc 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B * B ^ (4 * (3 * cS + 30) + 4) :=
            mul_le_mul (by linarith) (hTPowLeBPow _) (by positivity) hB0.le
        _ = B ^ (4 * (3 * cS + 30) + 4 + 1) := (pow_succ' B _).symm
    calc 4 * scaleFactor16 * T ^ (4 * (3 * cS + 30) + 4) = scaleFactor16 * (4 * T ^ (4 * (3 * cS + 30) + 4)) := by ring
      _ ≤ scaleFactor16 * B ^ (4 * (3 * cS + 30) + 4 + 1) := mul_le_mul_of_nonneg_left h5 hScalePos13.le
      _ ≤ X := hm _ (by omega)
  · have hInvBPowLeMin : (B ^ (12 * cS + 130))⁻¹ ≤ min τ (T ^ (12 * cS + 130))⁻¹ := by
      apply le_min
      · refine le_trans ?_ hτ
        apply inv_anti₀ (by linarith)
        exact le_trans hBetaLeB (by simpa using hBPowMono 1 (12 * cS + 130) (by omega))
      · exact inv_anti₀ (by positivity) (hTPowLeBPow _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hInvBPowLeMin hXNonneg18)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 10 * B ^ (12 * cS + 130) ≤ B ^ (12 * cS + 130 + 1) := by
      calc 10 * B ^ (12 * cS + 130) ≤ B * B ^ (12 * cS + 130) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = B ^ (12 * cS + 130 + 1) := (pow_succ' B _).symm
    calc 10 * scaleFactor16 * B ^ (12 * cS + 130) = scaleFactor16 * (10 * B ^ (12 * cS + 130)) := by ring
      _ ≤ scaleFactor16 * B ^ (12 * cS + 130 + 1) := mul_le_mul_of_nonneg_left h5 hScalePos13.le
      _ ≤ X := hm _ (by omega)

theorem intermediate_scale_product_bounds {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T)
    (hD1 : 1 ≤ D) (hHNonneg : 0 ≤ H) (hH : H ≤ 2 * T ^ 40)
    (hDTLe : D * T ^ (12 * cS + 262) ≤ 2 * Q) (hQUpper11 : Q ≤ 2 * U * T ^ 40) (hQLower13 : U * T ^ 40 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have hTPos4 : (0:ℝ) < T := by linarith
  have hOneLeT16 : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hTPowMono : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ hOneLeT16 hab
  have hTInvEq : (0:ℝ) < T ^ 40 := pow_pos hTPos4 _
  have hsq : H ^ 2 ≤ 4 * T ^ 80 := by
    have e : 4 * T ^ 80 = (2 * T ^ 40) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ hHNonneg hH 2
  have hDTPowLeFourU : D * T ^ (12 * cS + 222) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 262) ≤ 4 * U * T ^ 40 := by linarith
    have hsplit : T ^ (12 * cS + 262) = T ^ (12 * cS + 222) * T ^ 40 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hTInvEq
  have hQuotPos3 : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 222) := by positivity
    linarith
  have hULeQ : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 40 := mul_le_mul_of_nonneg_left (one_le_pow₀ hOneLeT16) hQuotPos3
    linarith
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T * (2 * T ^ 40) := mul_le_mul hP hH hHNonneg hTPos4.le
    have h2 : P * H * D * T ^ 41 ≤ T * (2 * T ^ 40) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 82 ≤ T ^ (12 * cS + 262) := by
      have e : T ^ (12 * cS + 262) = T ^ 82 * T ^ (12 * cS + 180) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) := le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using hTPowMono 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTPos4 82).le
      linarith
    have h4 : D * (4 * T ^ 82) ≤ D * T ^ (12 * cS + 262) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T * (2 * T ^ 40) * D * T ^ 41 = 2 * (D * T ^ 82) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 80) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have hSixteenTPowLe : 16 * T ^ (80 + 3 * cS) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (80 + 3 * cS) * T ^ (9 * cS + 142) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) := le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using hTPowMono 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTPos4 (80 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (80 + 3 * cS)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left hSixteenTPowLe hD0
    have e : D * (4 * T ^ 80) * T ^ (3 * cS) = 4 * (D * T ^ (80 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (80 + 3 * cS)) = 16 * (D * T ^ (80 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T * (D * (4 * T ^ 80)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hTPos4 (4 * (3 * cS + 30) + 4)).le
    have hSixtyFourTPowLe : 64 * T ^ (12 * cS + 205) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (12 * cS + 205) * T ^ 17 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 17 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using hTPowMono 1 17 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTPos4 (12 * cS + 205)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 205)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left hSixtyFourTPowLe hD0
    have e : 4 * T * (D * (4 * T ^ 80)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 205)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 205 = 12 * cS + 124 + 81 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 205)) = 64 * (D * T ^ (12 * cS + 205)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ hOneLeT16)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, hULeQ⟩

theorem exists_auxiliary_integer_scales {T β scaleFactor16 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ β) (hOneLeScale10 : 1 ≤ scaleFactor16)
    (hq : scaleFactor16 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ q)
    (hLogLe50 : Real.log q ≤ T) (hOneLeP3 : 1 ≤ P) (hP : P ≤ T) (hτ : β⁻¹ ≤ τ)
    (hHLower4 : T ^ 40 ≤ h) (hhUpper : (h : ℝ) ≤ 2 * T ^ 40) :
    ∃ ceilQuot floorQuot : ℕ, 1 ≤ ceilQuot ∧ 1 ≤ floorQuot ∧ (floorQuot : ℝ) * T ^ 40 ≤ q ∧ (q : ℝ) ≤ 2 * ceilQuot * T ^ (12 * cS + 262) ∧
      P * h * ceilQuot * T ^ 41 ≤ q ∧
      scaleFactor16 * (β * T ^ 3) ^ cS ≤ ((ceilQuot * h ^ 2 : ℕ) : ℝ) ∧ ((ceilQuot * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ floorQuot ∧
      4 * P * ((ceilQuot * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * floorQuot ∧
      4 * scaleFactor16 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((ceilQuot * h ^ 2 : ℕ) : ℝ) ∧
      scaleFactor16 * (β * T) ^ ch ≤ (floorQuot : ℝ) ∧ (floorQuot : ℝ) ≤ Real.exp T ∧
      scaleFactor16 * (β * T) ^ ch ≤ ((ceilQuot * h ^ 2 : ℕ) : ℝ) ∧ ((ceilQuot * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * scaleFactor16 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * floorQuot ∧
      10 * scaleFactor16 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((ceilQuot * h ^ 2 : ℕ) : ℝ) ∧
      10 * scaleFactor16 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      Real.log floorQuot ≤ T ∧ Real.log ((ceilQuot * h ^ 2 : ℕ) : ℝ) ≤ T := by
  have hTPos4 : (0:ℝ) < T := by linarith
  have hOneLeT16 : (1:ℝ) ≤ T := by linarith
  have hScalePos13 : (0:ℝ) < scaleFactor16 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 =
      (12 * cS + 262) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 262 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have hBetaOne2 : 1 ≤ β := le_trans (one_le_pow₀ hOneLeT16) hβ
  clear hβ
  have hTLeB3 : T ≤ β * T := le_mul_of_one_le_left hTPos4.le hBetaOne2
  have hBetaLeB : β ≤ β * T := le_mul_of_one_le_right (by linarith) hOneLeT16
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hHundredLeB : 100 ≤ B := by linarith
  have hOneLeBPow : 1 ≤ B ^ E := one_le_pow₀ hB1
  have hTPowKPos : 0 < T ^ k := pow_pos hTPos4 _
  have hTInvEq : 0 < T ^ 40 := pow_pos hTPos4 _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have hYBoundProductLeQ : scaleFactor16 * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc scaleFactor16 * T ^ k * T ^ 41 * B ^ E ≤ scaleFactor16 * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = scaleFactor16 * B ^ (k + 41 + E) := by rw [pow_add, pow_add]; ring
      _ ≤ Q := hq
  clear hq
  have hPowLeQ : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ scaleFactor16 * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ scaleFactor16 * B ^ E := by nlinarith
      nlinarith [mul_pos hTPowKPos (pow_pos hTPos4 41)]
    linarith
  have hOneLeTPow : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ hOneLeT16
  have hQPos : 0 < Q := by nlinarith [mul_pos hTPowKPos (pow_pos hTPos4 41)]
  set ceilQuot := ⌈Q / T ^ k⌉₊ with hCeilSpec
  set floorQuot := ⌊Q / T ^ 40⌋₊ with hLogQUpper
  have hOneLeQDiv : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ hTPowKPos]; nlinarith
  have hD1 : Q / T ^ k ≤ ceilQuot := Nat.le_ceil _
  have hCeilLtSucc : (ceilQuot : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQLeCeilMul : Q ≤ ceilQuot * T ^ k := by rw [div_le_iff₀ hTPowKPos] at hD1; linarith
  have hDTLe : (ceilQuot : ℝ) * T ^ k ≤ 2 * Q := by
    have : (ceilQuot : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (ceilQuot : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have hPowMono : T ^ 40 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hOneLeT16 (by omega)
  have hTwoLeQDiv : 2 ≤ Q / T ^ 40 := by
    rw [le_div_iff₀ hTInvEq]
    have : 2 * T ^ 40 ≤ T ^ 40 * T ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hOneLeT16]
    linarith
  have hFloorLe : (floorQuot : ℝ) ≤ Q / T ^ 40 := Nat.floor_le (by positivity)
  have hLtFloorSucc : Q / T ^ 40 < floorQuot + 1 := Nat.lt_floor_add_one _
  have hQLower13 : (floorQuot : ℝ) * T ^ 40 ≤ Q := by rw [le_div_iff₀ hTInvEq] at hFloorLe; linarith
  have hQUpper11 : Q ≤ 2 * floorQuot * T ^ 40 := by
    have : Q / T ^ 40 ≤ 2 * floorQuot := by linarith
    rw [div_le_iff₀ hTInvEq] at this; linarith
  have hOneLeCeil : (1 : ℝ) ≤ ceilQuot := by linarith
  have hOneLeFloor : (1 : ℝ) ≤ floorQuot := by linarith
  have hD0 : (0:ℝ) < ceilQuot := by linarith
  have hHNonneg2 : (0 : ℝ) ≤ h := by positivity
  have hOneLeTPowEighty : (1 : ℝ) ≤ T ^ 80 := one_le_pow₀ hOneLeT16
  have hTPowLeHSq : T ^ 80 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 80 = (T ^ 40) ^ 2 := by rw [← pow_mul]
    rw [e]; exact pow_le_pow_left₀ hTInvEq.le hHLower4 2
  have hCeilLeMulSq : (ceilQuot : ℝ) ≤ ceilQuot * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans hOneLeTPowEighty hTPowLeHSq) hD0.le; linarith
  have hYBNonneg : 0 ≤ scaleFactor16 * B ^ E := by positivity
  have hYBLeCeil : scaleFactor16 * B ^ E ≤ ceilQuot := by
    have h0 : scaleFactor16 * B ^ E ≤ scaleFactor16 * B ^ E * T ^ 41 := by
      have := mul_le_mul_of_nonneg_left hOneLeTPow hYBNonneg; linarith
    have h1 : scaleFactor16 * B ^ E * T ^ 41 * T ^ k ≤ ceilQuot * T ^ k := by
      have e : scaleFactor16 * B ^ E * T ^ 41 * T ^ k = scaleFactor16 * T ^ k * T ^ 41 * B ^ E := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 hTPowKPos
    linarith
  have hTwoPowLe : (2 : ℝ) * T ^ 40 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ hOneLeT16 (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this hTInvEq.le
    linarith
  have hYBLeFloor : scaleFactor16 * B ^ E ≤ floorQuot := by
    have h1 : scaleFactor16 * B ^ E * (2 * T ^ 40) ≤ scaleFactor16 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left hTwoPowLe hYBNonneg
    have h2 : scaleFactor16 * B ^ E * (2 * T ^ 40) ≤ floorQuot * (2 * T ^ 40) := by
      have e : scaleFactor16 * B ^ E * (T ^ k * T ^ 41) = scaleFactor16 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (floorQuot : ℝ) * (2 * T ^ 40) = 2 * floorQuot * T ^ 40 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hYBLeQ : scaleFactor16 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 40) hOneLeT16] : (1:ℝ) ≤ 2 * T ^ 40) hTwoPowLe
    have := mul_le_mul_of_nonneg_left h1 hYBNonneg
    have e : scaleFactor16 * B ^ E * (T ^ k * T ^ 41) = scaleFactor16 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((ceilQuot * h ^ 2 : ℕ) : ℝ) = ceilQuot * (h : ℝ) ^ 2 := by push_cast; ring
  have hELower : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, hCostLeSize⟩ := large_power_implies_scale_bounds hT hBetaOne2 hB hτ hOneLeScale10 hELower hYBLeFloor
  obtain ⟨hScaledLe, hTagCapacity, hIndexCardLe, hCostLeSize2⟩ := large_power_implies_scale_bounds hT hBetaOne2 hB hτ hOneLeScale10 hELower (le_trans hYBLeCeil hCeilLeMulSq)
  obtain ⟨-, -, -, hCostLeSize3⟩ := large_power_implies_scale_bounds hT hBetaOne2 hB hτ hOneLeScale10 hELower hYBLeQ
  rw [hk] at hDTLe
  obtain ⟨u1, hLeMul, hTripleDiffZero, u4, hComparison⟩ := intermediate_scale_product_bounds (H := (h : ℝ)) hT hP hOneLeCeil hHNonneg2 hhUpper hDTLe hQUpper11 hQLower13
  have hQLeExpT : Q ≤ Real.exp T := (Real.log_le_iff_le_exp hQPos).1 hLogLe50
  have hQuotPos3 : (0 : ℝ) < floorQuot := by linarith
  have hXNonneg18 : (0 : ℝ) < ceilQuot * (h : ℝ) ^ 2 := by linarith
  refine ⟨ceilQuot, floorQuot, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast hOneLeCeil, by exact_mod_cast hOneLeFloor, hQLower13, ?_, u1, hScaledLe, hLeMul, hTripleDiffZero, hIndexCardLe, a2, hComparison.trans hQLeExpT, hTagCapacity,
    u4.trans (hComparison.trans hQLeExpT), hCostLeSize, hCostLeSize2, hCostLeSize3, (Real.log_le_log hQuotPos3 hComparison).trans hLogLe50,
    (Real.log_le_log hXNonneg18 (u4.trans hComparison)).trans hLogLe50⟩
  have := mul_pos hD0 hTPowKPos
  linarith


end ZeroEstimates.WideScaleEstimates
