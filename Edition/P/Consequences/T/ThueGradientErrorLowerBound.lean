/- Reading edition
Uses common divisor and size bounds for the binary form gradient to derive a logarithmic
lower bound on the error at a Thue solution.
-/

module
public import P.Consequences.H.HomogeneousEvalAuxiliarySystem
import P.Consequences.B.BezoutPlaceLogLowerBound
import P.Consequences.H.HomogeneousEvalEulerIdentities
import P.Consequences.P.PlaceLogSumScalingInvariance

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2

private lemma thue_coordinates_eq_cast (x y : ℤ) (i : Fin 4) :
    homogeneousPointValues x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) := by
  fin_cases i <;> simp [homogeneousPointValues]

private lemma thue_log_deriv_eq_scaled_partials (n : ℕ) (φ : ℤ[X]) (x y : ℤ)
    (hImageY : ((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0) (i : Fin 4) :
    tangentLogMinor (homogeneousPointValues x y) (homogeneousDerivationValues n φ x y)
        (fun _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      1 / ((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) *
        ![((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((homogeneousEval (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((homogeneousEval (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] i := by
  fin_cases i <;> simp [tangentLogMinor, Matrix.det_unique, homogeneousPointValues, homogeneousDerivationValues] at hImageY ⊢ <;> field_simp

theorem thue_error_ge_log_coordinate_bound {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y R : ℤ} {B E : ℝ} (hm : m ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (heq : homogeneousEval n φ x y = m)
    (hImageY : homogeneousEval (n - 1) (n • φ - X * derivative φ) x y ≠ 0) (hR : R ≠ 0)
    (hDivEq2 : ∀ q : ℤ, q ∣ homogeneousEval (n - 1) (derivative φ) x y → q ∣ homogeneousEval (n - 1) (n • φ - X * derivative φ) x y → q ∣ R)
    (hPartial : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |((homogeneousEval (n - 1) (derivative φ) x y : ℤ) : ℝ)|
      |((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℝ)|)
    (hUpper : CorrectedPlaceLogSumBound (homogeneousParamValues n φ m) (homogeneousPointValues x y) (homogeneousDerivationValues n φ x y) E) :
    ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤ E := by
  classical
  have hEuler : x * homogeneousEval (n - 1) (derivative φ) x y + y * homogeneousEval (n - 1) (n • φ - X * derivative φ) x y =
      (n : ℤ) * m := by
    rw [euler_identity_homogeneousEval hn, heq]
  obtain ⟨a, b, ha, hb, hunit, hle⟩ := log_abs_le_normalized_place_sum hn hx hy hR hEuler hDivEq2 hPartial
  have hEvalRatNeZero : ((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hImageY
  have hc : 1 / ((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := one_div_ne_zero hEvalRatNeZero
  have hIndexJ := hUpper (fun v _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (a v))
    (fun w _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))
    (fun v => by rw [thue_log_deriv_eq_scaled_partials n φ x y hEvalRatNeZero]; exact mul_ne_zero hc (ha v))
    (fun w => by rw [thue_log_deriv_eq_scaled_partials n φ x y hEvalRatNeZero]; exact mul_ne_zero hc (hb w))
  have hfin : ∀ w : FinitePlace ℚ, ¬ ((∀ j, homogeneousParamValues n φ m j ≠ 0 → w (homogeneousParamValues n φ m j) = 1) ∧
      ∃ _ : Unit, w (homogeneousPointValues x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))) ≠ 1) := by
    rintro w ⟨imported_bound_spec, -, hs⟩
    apply hs
    rw [thue_coordinates_eq_cast]
    refine hunit w ?_
    have hm1 : w (m : ℚ) = 1 := by simpa [homogeneousParamValues] using imported_bound_spec (.inr 0) (by simpa [homogeneousParamValues] using hm)
    have hn1 : w (n : ℚ) = 1 := by
      simpa [homogeneousParamValues] using imported_bound_spec (.inr 1) (by simp [homogeneousParamValues]; omega)
    push_cast
    rw [map_mul, hn1, hm1, one_mul]
  simp only [hfin, thue_log_deriv_eq_scaled_partials n φ x y hEvalRatNeZero, ite_false, sub_zero] at hIndexJ
  have hrange : (Set.range fun w : FinitePlace ℚ => ![((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((homogeneousEval (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((homogeneousEval (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] (b w)).Finite :=
    (Set.finite_range _).subset (by rintro _ ⟨w, rfl⟩; exact ⟨b w, rfl⟩)
  have hsum := normalizedPlaceLogSum_mul_const hc _ _ ha hb hrange
  rw [normalizedPlaceLogSum, Module.finrank_self, Nat.cast_one, div_one] at hsum
  linarith

end ArithmeticResults.Integral
