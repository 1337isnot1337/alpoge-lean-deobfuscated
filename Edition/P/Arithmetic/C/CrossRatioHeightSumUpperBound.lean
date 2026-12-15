/- Reading edition
States that for at least thirteen pairwise nonproportional points, the cross-ratio height
sum is bounded by determinant height minus conductor, plus conductor and degree terms.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def CrossRatioHeightSumBound : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), pairwiseNonproportional x →
    crossRatioHeightSum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (cyclicDeterminantInverse x) - badPrimeConductor x) +
      10 * k ^ 2 * badPrimeConductor x + C * finrank ℚ F

end ArithmeticCore.UniformDegreeBound2
