/- Reading edition
States a Vojta-type inequality bounding the height of cyclic determinant products by
conductor, a small multiple of cross-ratio heights and discriminant, outside a
multihomogeneous exceptional set.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def CrossRatioHeightInequality : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), isMultihomogeneousNonzero G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwiseNonproportional x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (cyclicDeterminantInverse x) ≤ badPrimeConductor x + ε * crossRatioHeightSum x + log |(discr F : ℝ)| + C

def DiscriminantBoundImpliesInequality : Prop := StatementData.SharpDiscriminantPairHeightBound → CrossRatioHeightInequality

end ArithmeticCore.UniformDegreeBound2
