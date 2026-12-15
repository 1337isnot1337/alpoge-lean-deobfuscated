/- Reading edition
Shows that four integer vectors of equal squared norm with x1 + x2 = x3 + x4 have the sum
and both differences mutually orthogonal, by substitution and algebraic expansion.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

public section

namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

theorem equal_norm_orthogonality_holds : equalSum_orthogonality := by
  intro d m x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄ h
  have hx : x₄ = x₁ + x₂ - x₃ := by rw [h]; abel
  subst hx
  simp only [normSq4, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub,
    dotProduct_comm x₂ x₁, dotProduct_comm x₃ x₁, dotProduct_comm x₃ x₂] at h₁ h₂ h₃ h₄ ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
