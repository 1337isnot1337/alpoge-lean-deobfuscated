/- Reading edition
Bounds heights of sums, natural numbers and translations by natural numbers, and compares
logarithmic degree terms with the number field constant.
-/

import P.NumberFields.C.CurveInputHeightNonnegativity
import P.Arithmetic.C.CoefficientHouseSumsAndSubstitutions

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module Height Polynomial ArithmeticCore.D

variable {F : Type} [Field F] [NumberField F]

theorem height_add_le3 (x y : F) : StatementData.ht (x + y) ≤ StatementData.ht x + StatementData.ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have slotDegree : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_add_le x y
  rw [slotDegree] at h
  unfold StatementData.ht
  rw [div_le_iff₀ hd]
  have e : (logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F + Real.log 2) * finrank ℚ F =
      logHeight₁ x + logHeight₁ y + finrank ℚ F * Real.log 2 := by
    field_simp
  rw [e]
  linarith

theorem height_nat_cast_le3 (n : ℕ) : StatementData.ht (n : F) ≤ Real.log (1 + n) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have slotDegree : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have e : (n : F) = ∑ _k ∈ Finset.range n, (1 : F) := by simp
  have h := logHeight₁_sum_le (Finset.range n) (fun _ => (1 : F))
  simp only [logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range, slotDegree] at h
  have hLogNLeLogOneAddN : Real.log n ≤ Real.log (1 + n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by linarith)
  unfold StatementData.ht
  rw [e, div_le_iff₀ hd]
  nlinarith

theorem height_add_nat_cast_le (u : F) (n : ℕ) :
    StatementData.ht (u + n) ≤ StatementData.ht u + Real.log 2 + Real.log (1 + n) := by
  linarith [height_add_le3 u (n : F), height_nat_cast_le3 (F := F) n]

theorem height_sub_nat_cast_le (u : F) (n : ℕ) :
    StatementData.ht (u - n) ≤ StatementData.ht u + Real.log 2 + Real.log (1 + n) := by
  have h1 := (ArithmeticCore.F.hA8 F (u - n)).2.2.2.2
  have h2 := height_add_nat_cast_le (-u) n
  have h3 := (ArithmeticCore.F.hA8 F u).2.2.2.2
  rw [show -(u - n) = -u + n by ring] at h1
  linarith

theorem log_one_add_le_of_le_add {d D j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d + D) :
    Real.log (1 + j) ≤ 1 + Real.log d + D := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (j : ℝ) ≤ d + D := by exact_mod_cast hj
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (1 : ℝ) + j ≤ (2 * d) * (1 + D) := by nlinarith
  have h2 : Real.log (1 + j) ≤ Real.log 2 + Real.log d + Real.log (1 + D) := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (by positivity) h1
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h4 : Real.log (1 + D) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + D by linarith)
    linarith
  linarith

theorem one_add_log_degree_le_field_constant : 1 + Real.log (finrank ℚ F) ≤ fieldConstant2 F := by
  have h0 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
  have h1 := log_root_discriminant_nonneg F
  unfold fieldConstant2
  nlinarith

end ArithmeticCore.NumberFields
