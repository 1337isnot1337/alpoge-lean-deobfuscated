/- Reading edition
Bounds a weighted sum over primes p ≤ Z of log p times normalized quartic kernel
integrals, replacing x by m² with √x ≤ m < √x + 1 at cost 24(2 log Z + 2)/√x.
-/

module
public import P.AuxiliaryBounds.P.PrimeSumSquareReplacement

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Real
noncomputable section
namespace ZeroEstimates.Field.Quantitative2

theorem prime_sum_replace_by_square {x x' Z : ℝ} {m : ℕ} {sh : ℕ → ℝ} (hShiftLift2 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) (hx : 1 ≤ x)
    (hSqrtLeM2 : √x ≤ m) (hms : (m : ℝ) < √x + 1) (hDataZ : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (quarticKernelIntegral ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          quarticKernelIntegral (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have hInterp := sum_prime_log_mul_kappa_diff_le (κ := quarticKernelIntegral)
    (fun y₀ y₁ h₀ h₁ => quartic_average_log_variation_le h₀ h₁) hx0 hlo hhi hDataZ
  rw [sum_primes_Iic_eq_Ioc, sum_primes_Iic_eq_Ioc, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) hInterp
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  obtain ⟨hFormulaFst, hFormulaSnd⟩ := hShiftLift2 p
  set A := quarticKernelIntegral (x / p) / x
  set B := quarticKernelIntegral ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2
  set C := quarticKernelIntegral (x' / p) / x'
  have hT : 0 ≤ log (p : ℝ) * |B - A| := mul_nonneg hl (abs_nonneg _)
  have hy : log (p : ℝ) * (A - B) ≤ log (p : ℝ) * |B - A| := by
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [abs_sub_comm]
    exact le_abs_self _
  calc sh p * log (p : ℝ) * (A - C) - sh p * log (p : ℝ) * (B - C)
      = sh p * (log (p : ℝ) * (A - B)) := by ring
    _ ≤ sh p * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_left hy hFormulaFst
    _ ≤ 1 * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_right hFormulaSnd hT
    _ = log (p : ℝ) * |B - A| := one_mul _

end ZeroEstimates.Field.Quantitative2
