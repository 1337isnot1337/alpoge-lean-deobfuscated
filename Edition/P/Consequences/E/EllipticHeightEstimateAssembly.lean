/- Reading edition
Combines ten conditional results on heights, torsion coordinates, complex uniformization
and periods to derive the overall elliptic estimate.
-/

module
public import P.Consequences.E.EllipticTorsionHeightStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds

theorem elliptic_estimate_of_auxiliary_bounds (h₁ : ComplexEmbeddingHeightBound) (h₂ : PolynomialEvalHeightBound3)
    (h₃ : LocalToGlobalHeightBound2) (h₄ : NonarchimedeanTorsionXBound) (h₅ : TorsionFromUniformization)
    (h₆ : TranslatedTorsionDescent) (h₇ : TorsionCoordinateBounds) (h₈ : HalfPeriodProductOfComplexUniformization)
    (h₉ : PeriodRatioBoundAssembly) (h₁₀ : EllipticHeightAssembly) : ValueBoundsFromTorsionEstimates := by
  intro hKeyLe hSP hAdmissible hRestriction hLatticeBound
  have hW := h₅ hKeyLe
  exact h₁₀ h₁ h₂ h₃ (h₇ (h₆ hW) (h₄ hRestriction) hLatticeBound) (h₉ hSP hAdmissible hLatticeBound hW (h₈ hKeyLe))

end ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds
