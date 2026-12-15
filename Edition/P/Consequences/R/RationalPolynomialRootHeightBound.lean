/- Reading edition
Bounds the height of a number field root of a nonzero rational polynomial by an explicit
expression in its prescribed size parameters.
-/

module
public import P.Consequences.E.ExplicitRationalFunctionHeightError

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

theorem height_root_le_rational_size_bound {q : ℚ[X]} {e H : ℕ} (hqNeZero12 : q ≠ 0) (hq : RationalPolynomialSize q e H)
    (F : Type) [Field F] [NumberField F] (x : F) (hx : aeval x q = 0) : ht x ≤ rationalHeightErrorBound e H := by
  have hq' := hq
  obtain ⟨m, hm0, hMLeH, -⟩ := hq
  have hH : 1 ≤ H := le_trans hm0 hMLeH
  have h1 : RationalPolynomialSize (1 : ℚ[X]) e H := by
    refine ⟨1, Nat.one_pos, hH, ?_, fun i => ?_⟩
    · simp
    · by_cases hi : i = 0
      · exact ⟨1, by exact_mod_cast hH, by simp [hi]⟩
      · exact ⟨0, by simp, by simp [hi, Polynomial.coeff_one]⟩
  have h := rational_function_height_error (p := q) (q := 1) isCoprime_one_right hq' h1 F x
  have hqDegNe : q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact hqNeZero12 (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have hHtNonneg : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0 : ht (0 : F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree * ht x :=
        le_mul_of_one_le_left hHtNonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hqDegNe)
    _ ≤ |q.natDegree * ht x| := le_abs_self _
    _ ≤ rationalHeightErrorBound e H := h

end ArithmeticResults
