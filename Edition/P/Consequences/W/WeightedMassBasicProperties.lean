/- Reading edition
Proves the weighted mass of a point is nonnegative and is invariant under the rescaling
(a, b, x) ↦ (u⁴a, u⁶b, u²x) by any nonzero u.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

variable {F : Type} [Field F] [NumberField F]

theorem weightedMass_nonneg (a b x : F) : 0 ≤ weightedPointHeight2 a b x := by
  unfold weightedPointHeight2
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  exact div_nonneg (logHeight_nonneg _) (by positivity)

theorem weightedMass_scale_invariant {u : F} (hu : u ≠ 0) (a b x : F) :
    weightedPointHeight2 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = weightedPointHeight2 a b x := by
  have h : ![(u ^ 2 * x) ^ 6, (u ^ 4 * a) ^ 3, (u ^ 6 * b) ^ 2] =
      u ^ 12 • ![x ^ 6, a ^ 3, b ^ 2] := by
    ext i; fin_cases i <;> simp <;> ring
  simp only [weightedPointHeight2, h, logHeight_smul_eq_logHeight _ (pow_ne_zero 12 hu)]

end ArithmeticResults.Integral
