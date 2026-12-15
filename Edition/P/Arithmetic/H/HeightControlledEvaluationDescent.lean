/- Reading edition
Establishes linear descent for the family of evaluation maps from a height-controlled ring
followed by the corresponding field extension maps.
-/

module
public import P.Arithmetic.L.LinearDescentForPolynomialCongruences
public import P.Arithmetic.S.SmallHeightKernelVectors

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem linear_descent_height_controlled_eval {Ω : Type} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)] :
    LinearDescent fun o => (algebraMap (F o) (k o)).comp (heightControlledRing.value2 (F := F) (H := H) o) := by
  refine ⟨fun b hb => ?_, fun m n _ _ M b h => ?_, fun m n _ _ M c γ _ l hγ hl => ?_⟩
  · apply Subtype.ext
    funext o
    have := hb o
    rw [RingHom.comp_apply, map_eq_zero] at this
    exact this.trans (map_zero (heightControlledRing.value2 (F := F) (H := H) o)).symm
  · exact heightControlledRing.exists_solution_of_pointwise_solvable M b k h
  · exact heightControlledRing.exists_small_kernel_vector_avoiding M k c γ hγ l hl

end ArithmeticCore.FrobeniusProjectiveFiltration
