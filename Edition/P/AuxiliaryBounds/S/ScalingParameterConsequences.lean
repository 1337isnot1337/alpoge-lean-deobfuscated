/- Reading edition
Derives the chain of power inequalities between T, β and Λ needed to instantiate the
scaling conventions, once in a product form and once with a maximum against G.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup
import P.AuxiliaryBounds.I.InfiniteDepthScalingBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ScalingConsequences
open ZeroEstimates

theorem param_chain_bounds {T β Λ : ℝ} {a cH aH c : ℕ} (hTGe2 : 100 ≤ T) (hTPowLe13 : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (hAHDef2 : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (hCLarge5 : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have hOneLeT21 : 1 ≤ T := by linarith
  have hTPos21 : 0 < T := by linarith
  have hOneLeBeta8 : 1 ≤ β := (one_le_pow₀ hOneLeT21).trans hTPowLe13
  have hOneLeBetaT8 : 1 ≤ β * T := by nlinarith
  have hPowLeBeta : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ hOneLeT21 hm).trans hTPowLe13
  have hTLePow : T ≤ T ^ a := le_self_pow₀ hOneLeT21 (by omega)
  have hMulPowLe : β * T ^ a ≤ (β * T) ^ a := ScalingConsequences.defect_eq_sum_eta hOneLeBeta8 hTPos21.le (by omega)
  have hOneLeMul : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le hOneLeBeta8 (hOneLeT21.trans hTLePow)
  have hPowLe : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, hAHDef2]; ring_nf
  have hPowMulLe : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left hTPos21.le hOneLeBeta8
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(hTLePow.trans (le_mul_of_one_le_left (by positivity) hOneLeBeta8)).trans (le_self_pow₀ hOneLeMul (by omega)),
    by rw [one_div]; exact inv_anti₀ hTPos21 hTLePow, ?_, ?_, hPowLe⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (hPowLeBeta _ hCLarge5)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hOneLeBetaT8 hc
      _ ≤ Λ := hΛ

theorem param_chain_bounds_max {T β Λ G e : ℝ} {shiftedExponent combinedExponent c : ℕ} (hTGe2 : 100 ≤ T) (hTPowLe13 : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (hRatioPowLe3 : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * shiftedExponent))⁻¹)
    (hTwentyLe3 : 20 ≤ combinedExponent) (hc : 20 * (combinedExponent + 20 * shiftedExponent) ≤ c) (hCLarge5 : 4 * (20 * shiftedExponent + 20) ≤ c) (hOneLe49 : 1 ≤ shiftedExponent) :
    T ^ 20 ≤ max G ((β * T) ^ combinedExponent) ∧ (T ^ (20 * shiftedExponent))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * shiftedExponent))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ combinedExponent) / (T ^ (20 * shiftedExponent))⁻¹) ^ 20 ≤ Λ := by
  have hOneLeT21 : 1 ≤ T := by linarith
  have hTPos21 : 0 < T := by linarith
  have hOneLeBeta8 : 1 ≤ β := (one_le_pow₀ hOneLeT21).trans hTPowLe13
  have hOneLeBetaT8 : 1 ≤ β * T := by nlinarith
  have hTPowPos : 0 < T ^ 20 := by positivity
  have hTPowLe : T ^ 20 ≤ T ^ (20 * shiftedExponent) := pow_le_pow_right₀ hOneLeT21 (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ hTPowPos hTPowLe, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left hTPos21.le hOneLeBeta8
      _ ≤ (β * T) ^ combinedExponent := pow_le_pow_right₀ hOneLeBetaT8 hTwentyLe3
  · have h : ((T ^ (20 * shiftedExponent))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * shiftedExponent + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hOneLeT21 hCLarge5).trans hTPowLe13)
  · rcases le_total G ((β * T) ^ combinedExponent) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * shiftedExponent) ≤ (β * T) ^ (20 * shiftedExponent) := by
        gcongr; exact le_mul_of_one_le_left hTPos21.le hOneLeBeta8
      calc ((β * T) ^ combinedExponent * T ^ (20 * shiftedExponent)) ^ 20 ≤ ((β * T) ^ combinedExponent * (β * T) ^ (20 * shiftedExponent)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (combinedExponent + 20 * shiftedExponent)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ hOneLeBetaT8 hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ hRatioPowLe3
      have hGNonneg : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hGNonneg he0 hee) 20

end ZeroEstimates.Field.Quantitative2.ScalingConsequences
