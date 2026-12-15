/- Reading edition
Combines the Witt addition formula and carry identities to express a translated chart
polynomial difference using a normalized carry polynomial and logarithmic derivative.
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

theorem chart_difference_of_witt_laws : wittLawsImplyChartDifference := by
  intro hGrowthAux hSecondAux p _ k _ b ρ hρ
  obtain ⟨b₀, hb⟩ : ∃ b₀, b.coeff 0 = b₀ := ⟨_, rfl⟩
  obtain ⟨ρ₀, hRhoCoeff⟩ : ∃ ρ₀, ρ.coeff 0 = ρ₀ := ⟨_, rfl⟩
  rw [hRhoCoeff] at hρ
  obtain ⟨x, hx⟩ : ∃ x : k[X], C ρ₀⁻¹ * (X - C b₀) = x := ⟨_, rfl⟩
  obtain ⟨hHeightMapIff, hsymm, hAevalHomog, hOverlap, -⟩ := hGrowthAux p Fact.out k[X]
  have hcomp : (signedWittAddCorrection p (X - 1 : k[X]) 1).comp x = signedWittAddCorrection p (x - 1) 1 := by
    have h := hHeightMapIff k[X] (compRingHom x) (X - 1) 1
    simp only [coe_compRingHom_apply] at h
    rwa [sub_comp, X_comp, one_comp] at h
  have hCRhoMul : C ρ₀ * (x - 1) = X - C b₀ - C ρ₀ := by
    rw [← hx, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρ, C_1, one_mul, mul_one]
  have key : signedWittAddCorrection p (C ρ₀) (C b₀) + signedWittAddCorrection p (X - C b₀ - C ρ₀) (C b₀ + C ρ₀) =
      signedWittAddCorrection p (X - C b₀ - C ρ₀) (C ρ₀) + signedWittAddCorrection p (X - C b₀) (C b₀) := by
    have h := hOverlap (C ρ₀) (C b₀) (X - C b₀ - C ρ₀)
    rwa [add_comm (C ρ₀) (C b₀), sub_add_cancel] at h
  have hC : C (signedWittAddCorrection p b₀ ρ₀) = signedWittAddCorrection p (C ρ₀) (C b₀) := by
    rw [hsymm, ← (hGrowthAux p Fact.out k).1 k[X] C]
  unfold wittChartPolynomial normalizedSecondCoeff
  rw [WittVector.add_coeff_zero, (hSecondAux p k b ρ).1, hb, hRhoCoeff, hx, hcomp, mul_add, ← C_mul,
    mul_div_cancel₀ _ (pow_ne_zero p hρ), C_pow, ← hAevalHomog, hCRhoMul, mul_one, C_add, C_add, hC,
    C_add, sub_add_eq_sub_sub X]
  linear_combination key

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
