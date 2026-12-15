/- Reading edition
Shows every quadruple with x1 + x2 = x3 + x4 is either degenerate or one of the sum and
two difference vectors is nonzero and dominates the others in primitive squared norm.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

@[expose] public section

namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

theorem cases : DegenerateOrPrimitiveDominance := by
  intro d x₁ x₂ x₃ x₄ _
  by_cases h : x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨hu, hWitness, hw⟩ := h
  have hv' : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr hWitness
  have hw' : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr hw
  rcases le_total (normSq4 (primitivePart (x₁ - x₃))) (normSq4 (primitivePart (x₁ + x₂))) with h1 | h1 <;>
  rcases le_total (normSq4 (primitivePart (x₁ - x₄))) (normSq4 (primitivePart (x₁ + x₂))) with h2 | h2 <;>
  rcases le_total (normSq4 (primitivePart (x₁ - x₄))) (normSq4 (primitivePart (x₁ - x₃))) with h3 | h3 <;>
  first
    | exact Or.inl ⟨hu, hv', hw', by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨hv', hu, hw', by omega, by omega⟩)
    | exact Or.inr (Or.inr ⟨hw', hu, hv', by omega, by omega⟩)

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
