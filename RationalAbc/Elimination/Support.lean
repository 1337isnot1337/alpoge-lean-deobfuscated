import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Divisors preserve variable support

Project 11, P.M85644, theorem w053693. Original mathematics:
Alpöge–Anonymous–Claude. If a nonzero polynomial uses only variables in S,
every divisor uses only variables in S. The degree in each variable is
additive under multiplication of nonzero polynomials over a field.

The original argument is retained, with descriptive names and an explicit
natural-number positivity argument replacing the final `omega` step. The
standalone proof imports Mathlib only; no upstream proof is imported.
-/

open MvPolynomial

namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 89–90
def DivisorPreservesSupport : Prop :=
  ∀ (σ K : Type) [Field K] (S : Set σ) (F R : MvPolynomial σ K),
    R ≠ 0 → R ∈ supported K S → F ∣ R → F ∈ supported K S

-- Project 11 · P.M85644 · lines 7–17 · adapted
theorem divisor_preserves_support : DivisorPreservesSupport := by
  intro σ K _ S F R hR hRS hDiv
  obtain ⟨G, rfl⟩ := hDiv
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Nat.le_add_right _ _))

end RationalAbcReading.Elimination
