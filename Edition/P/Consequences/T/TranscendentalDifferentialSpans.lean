/- Reading edition
Shows that every Kähler differential is a scalar multiple of dt when the characteristic is
zero and the field is finite over k(t) for transcendental t.
-/

module
public import P.Consequences.H.HyperellipticSquareProductReduction
public import P.Consequences.D.DifferentialsAndLocalDifferentExponents

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

open IntermediateField

theorem surjective_smul_differential : DifferentialsGeneratedByDt := by
  intro k K _ _ _ _ t ht _
  obtain ⟨δ, -, hD⟩ := ArithmeticResults.Curves2.IntegralBasisCharts.CorrectionSumBoundedByDisc.exists_derivation_spanning_differentials k K t ht
  intro ω
  have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hle : Submodule.span K (Set.range (KaehlerDifferential.D k K)) ≤
      K ∙ KaehlerDifferential.D k K t := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [hD u]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.mp (hle hω)

end ArithmeticResults.HyperellipticHeights
