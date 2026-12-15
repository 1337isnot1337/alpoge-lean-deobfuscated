/- Reading edition
Establishes invariance of the partial product under simultaneous modular transformation of
its second argument and supporting subspace when the first imaginary part is sufficiently
large.
-/

module

public import P.AdditionalResults.I.InvariantPartialProductExpansion

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

theorem IsAdmissibleData.exists_partialProduct_SL2Z_invariant (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      partialProduct c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = partialProduct c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, hHSpec, hHBound⟩ := H.exists_log_expansion_partialProduct
  have hMapSupported : (g.1.map ((↑) : ℤ → ZMod p) * ψ).IsAdmissible13 t := by
    refine hψ.left ?_
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one]; exact one_ne_zero
  obtain ⟨Y₁, hYOne⟩ := hHBound ψ hψ τ₂
  obtain ⟨Y₂, hYTwo⟩ := hHBound _ hMapSupported (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(hYTwo τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (hYOne τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [hHSpec ψ hψ g]

end LargeGaloisImages.E
