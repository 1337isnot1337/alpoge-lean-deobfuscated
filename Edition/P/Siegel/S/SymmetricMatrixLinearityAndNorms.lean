/- Reading edition
Shows the symmetrization map from upper-triangular coordinates is additive, homogeneous
and zero-preserving, with entry and matrix-vector norm bounds and symmetry of quadratic
dot products.
-/

import Mathlib
import P.Siegel.S.SiegelUniformizationSetup

set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization.SymCoords
open Matrix

variable {g : ℕ}

lemma sym_isSymm2 (v : Point3 g) : (sym v).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dite_eq_right (not_le.mpr h), dite_eq_left h.le]
  · rfl
  · rw [dite_eq_left h.le, dite_eq_right (not_le.mpr h)]

lemma sym_add (v w : Point3 g) : sym (v + w) = sym v + sym w := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> rfl

lemma sym_smul (c : ℂ) (v : Point3 g) : sym (c • v) = c • sym v := by
  ext i j
  simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> rfl

lemma sym_zero : sym (0 : Point3 g) = 0 := by
  ext i j
  simp only [sym, of_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl

lemma norm_sym_entry_le (w : Point3 g) (i j : Fin g) : ‖sym w i j‖ ≤ ‖w‖ := by
  simp only [sym, of_apply]
  split_ifs <;> exact norm_le_pi_norm w _

lemma norm_dotProduct_le3 (x y : Fin g → ℂ) : ‖x ⬝ᵥ y‖ ≤ g * (‖x‖ * ‖y‖) :=
  calc ‖x ⬝ᵥ y‖ = ‖∑ i, x i * y i‖ := rfl
    _ ≤ ∑ i, ‖x i * y i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin g, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
    _ = g * (‖x‖ * ‖y‖) := by simp

lemma norm_sym_mulVec_le (w : Point3 g) (x : Fin g → ℂ) : ‖sym w *ᵥ x‖ ≤ g * (‖w‖ * ‖x‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    calc ‖(sym w *ᵥ x) i‖ = ‖∑ j, sym w i j * x j‖ := rfl
      _ ≤ ∑ j, ‖sym w i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin g, ‖w‖ * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_sym_entry_le w i j) (norm_le_pi_norm x j) (norm_nonneg _)
          (norm_nonneg _)
      _ = g * (‖w‖ * ‖x‖) := by simp

lemma dotProduct_mulVec_symm_comm {τ : CoordinateFamily g} (hτ : τ.IsSymm) (x z : Fin g → ℂ) :
    x ⬝ᵥ τ *ᵥ z = z ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

end Siegel2.AnalyticUniformization.SymCoords
