/- Reading edition
Shows that simultaneously transforming the second argument and its matrix parameter
preserves the partial product when the first argument has sufficiently large imaginary
part.
-/

module
public import P.Consequences.P.PartialProductLogarithmicQExpansionPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

theorem IsAdmissibleData.eventually_partial_product_smul_eq (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      partialProduct c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = partialProduct c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, hDistEq, hlog⟩ := H.exists_partial_product_expansion
  have hDetAux4 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
    rw [Matrix.det_mul, hψ]
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one, one_mul]
  obtain ⟨Y₁, hYSpec2⟩ := hlog ψ hψ τ₂
  obtain ⟨Y₂, hPos29⟩ := hlog _ hDetAux4 (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(hPos29 τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (hYSpec2 τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [hDistEq ψ hψ g]

end ArithmeticResults
