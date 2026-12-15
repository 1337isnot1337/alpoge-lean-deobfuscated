/- Reading edition
Proves the genus one case of the cover argument by unpacking a parametrization and
comparing the power of X with exponent 1/(g+1).
-/

module
public import P.Arithmetic.I.IntegralPointCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis

namespace EllipticCaseBound

theorem pow_rpow_le_rpow_reciprocal {X : ℝ} (hX : 1 ≤ X) (N g : ℕ) :
    (X ^ N) ^ (1 / (((g + 1) * N : ℕ) + 1 : ℝ)) ≤ X ^ (1 / (g + 1 : ℝ)) := by
  have h0 : (0 : ℝ) ≤ X := zero_le_one.trans hX
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  apply Real.rpow_le_rpow_of_exponent_le hX
  push_cast
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) < ((g : ℝ) + 1) * N + 1 := by positivity
  rw [mul_one_div, div_le_div_iff₀ hd hg]
  nlinarith

end EllipticCaseBound

open EllipticCaseBound in
theorem elliptic_case_bound_holds : EllipticCaseBound := by
  intro K₁ m N g X S hK hX hP
  obtain ⟨a, b, φ, hd, ha, hb, hS, hFiberSum⟩ := hP
  have hX' : (1 : ℝ) ≤ X ^ N := one_le_pow₀ hX
  have hcard : S.card ≤ N * (S.image φ).card :=
    Finset.card_le_mul_card_image S N fun w _ => hFiberSum w
  have hT := hK ((g + 1) * N) (X ^ N) hX' a b (S.image φ) hd ha hb (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hS x hx)
  have hPowBound8 := pow_rpow_le_rpow_reciprocal hX N g
  calc (S.card : ℝ) ≤ N * (S.image φ).card := by exact_mod_cast hcard
    _ ≤ N * (K₁ ((g + 1) * N) * (X ^ N) ^ (1 / (((g + 1) * N : ℕ) + 1 : ℝ))) := by gcongr
    _ ≤ N * (K₁ ((g + 1) * N) * X ^ (1 / (g + 1 : ℝ))) := by gcongr
    _ = N * K₁ ((g + 1) * N) * X ^ (1 / (g + 1 : ℝ)) := by ring

end ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis
