/- Reading edition
Under the splitting bound, grid contractions give an approximation modulo ℤ to a multiple
of the boundary tensor power. For nonempty Q, refinement realizes n copies when n ≤ hkj.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts
public import P.Auxiliary.L.LogComplexityFunctionals
import P.Auxiliary.W.WordExpansionOfTensorPowers

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem gridContraction_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : GridCell g → ι → (CellSide → Q) → ℚ) :
    gridContraction2 (fun s => ∑ i, B s i) = ∑ i : GridCell g → ι, gridContraction2 fun s => B s (i s) :=
  WordProducts.gridContraction_sum B
theorem abs_gridContraction_le (B : GridCell g → (CellSide → Q) → ℚ) (x) : |(gridContraction2 B x :
    ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  WordProducts.abs_gridContraction_le B x
theorem val_gridContraction_le {P : Type} (F : TensorValuation P) (B : GridCell g → (CellSide →
    Q) → ℚ) (Φ : GridEdge g → P) :
    F.val (mkLabeled (gridContraction2 B) (Φ ∘ boundaryEdge)) ≤ ∑ s, F.val (mkLabeled (B s) (Φ ∘ cellEdge s)) :=
  WordProducts.val_gridContraction_le F B Φ

variable (L : Fin 3 → (CellSide → Q) → ℚ)

theorem tensor_sum_eq_sum_initial_zero_sets (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    fixedMultiplicityTensor L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * restrictedMultiplicityTensor L k τ M z :=
  WordProducts.tensor_sum_eq_sum_initial_zero_sets L τ hμ z
theorem remaining_factor_congr (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CellSide → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : restrictedMultiplicityTensor L k τ M z = restrictedMultiplicityTensor L k τ M z' :=
  WordProducts.remaining_factor_congr L τ M h

theorem exists_profile_sum_approx {e b : ℝ} (h : Split2 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (BoundaryIndex g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * tensorPow j (oppositeBoundaryDelta g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ admissibleMultiplicityFamilies g k j A A', (bigTensor (X := fun _ _ => Fin k → Q) (fun i =>
            multiplicityContraction L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  WordProducts.exists_profile_sum_approx h g k j A A' θ

theorem exists_tensorPow_grid_refinement [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : BoundaryIndex (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : BoundaryIndex a → Fin n → Q,
      tensorPow n (oppositeBoundaryDelta a Q) x = tensorPow j (oppositeBoundaryDelta (a * h) (Fin k → Q)) fun e => r e (x (coarsenBoundary e)) :=
  WordProducts.exists_tensorPow_grid_refinement hn

end TensorWordExpansion

end AuxiliaryTheory
