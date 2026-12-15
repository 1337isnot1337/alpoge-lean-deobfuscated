/- Reading edition
Uses rational linearity of residue ratios to show that left multiplication of the input
matrix scales the determinant of embedded residue ratios by the corresponding determinant.
-/

import P.ExplicitBounds.L.LocalDeterminantFramework

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open Polynomial NumberField IsDedekindDomain ProjectiveEstimates.LevelBounds

private theorem residue_ratio_zero (hLinearCoeff2 : RatioLinear) {F : Type} [Field F] [NumberField F]
    {d : ℕ} (x₀ : F) :
    LevelBounds.rootVariation x₀ (0 : Fin d → ℚ) = 0 := by
  have h := hLinearCoeff2 F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h

private theorem residue_ratio_sum_smul (hLinearCoeff2 : RatioLinear) {F : Type} [Field F] [NumberField F]
    {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    LevelBounds.rootVariation x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * LevelBounds.rootVariation x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using residue_ratio_zero hLinearCoeff2 x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hLinearCoeff2 F d x₀ (c a) (u a), ih]

private theorem matrix_mul_row_eq_sum_smul {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem embedMatrix_mul (hLinearCoeff2 : RatioLinear) {F L : Type} [Field F] [NumberField F]
    [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) :
    ratioMatrix x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * ratioMatrix x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [ratioMatrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Rat.coe_castHom]
  rw [matrix_mul_row_eq_sum_smul, residue_ratio_sum_smul hLinearCoeff2 x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]

theorem log_factor_det_mul_of_linearity : DetMulFromLinear := by
  intro hLinearCoeff2 F L _ _ _ _ d s x₀ ψ C v
  rw [embedMatrix_mul hLinearCoeff2, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]

end ArithBounds.ProjectiveEstimates.LevelPolynomials
