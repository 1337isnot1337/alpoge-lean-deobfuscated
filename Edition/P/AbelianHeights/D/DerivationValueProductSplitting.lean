/- Reading edition
Shows the derivation-based value of a product over appended coordinates splits as one
factor times the value of the other, when the extra derivations kill the old coordinates
and are dual to the new ones.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GenericPairing
open ArithmeticCore.AbelianHeights2.Dual

variable [Algebra AlgebraicNumbers3 ℂ]

theorem value_mul_append_dual {Φ : Type} [Field Φ] {g : ℕ} (l : Φ →+* ℂ) (f₁ f₂ : Φ) (y z : Fin g → Φ)
    (D E : Fin g → Derivation AlgebraicNumbers3 ℂ ℂ) (hD : ∀ k j, D k (l (z j)) = 0)
    (hE : ∀ k j, E k (l (z j)) = if k = j then 1 else 0) :
    value2 (f₁ * f₂) (Fin.append y z) l (Fin.append D E) = l f₂ * value2 f₁ y l D := by
  unfold value2
  have hM : (Matrix.of fun k j => (Fin.append D E) k (l (Fin.append y z j))).det =
      (Matrix.of fun k j => D k (l (y j))).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have hB : (Matrix.of fun k j => (Fin.append D E) k (l (Fin.append y z j))).submatrix
        finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (Matrix.of fun k j => D k (l (y j))) 0
          (Matrix.of fun k j => E k (l (y j))) 1 := by
      ext (i | i) (j | j) <;>
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.one_apply, hD, hE]
    rw [hB, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [hM, map_mul]
  ring

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GenericPairing
