/- Reading edition
Shows a monotone sequence of intermediate fields of a number field stabilizes on some step
between jL and (j+1)L with j below the field degree over ℚ.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

theorem exists_stable_intermediateField_step {F : Type} [Field F] [NumberField F]
    (K : ℕ → IntermediateField ℚ F) (hK : Monotone K) (L : ℕ) :
    ∃ j < finrank ℚ F, K (j * L) = K ((j + 1) * L) := by
  by_contra hcon
  push Not at hcon
  have hAMono : ∀ n, finrank ℚ (K n) ≤ finrank ℚ F := fun n =>
    Submodule.finrank_le (K n).toSubalgebra.toSubmodule
  have key : ∀ j ≤ finrank ℚ F, j + 1 ≤ finrank ℚ (K (j * L)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K (0 * L))).ne'
    | succ j ih =>
      intro hj
      have hBMono := ih (by omega)
      have hle : K (j * L) ≤ K ((j + 1) * L) := hK (Nat.mul_le_mul_right L (Nat.le_succ j))
      have hlt : finrank ℚ (K (j * L)) < finrank ℚ (K ((j + 1) * L)) := by
        by_contra hNegOne2
        exact hcon j (by omega) (IntermediateField.eq_of_le_of_finrank_le hle (not_lt.mp hNegOne2))
      omega
  have h1 := key _ le_rfl
  have h2 := hAMono (finrank ℚ F * L)
  omega

end ArithmeticResults.Integral
