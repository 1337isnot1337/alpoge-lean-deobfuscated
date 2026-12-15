/- Reading edition
Shows the absolute logarithmic height of algebraic numbers equals the field log height
divided by degree, and proves submultiplicativity and the integer power rule.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.A.AffineHeightAndPlaceApproximation
import P.AdditionalResults.L.LatticeSeminormsAndAlgIndependence
set_option autoImplicit false
open Polynomial Filter IntermediateField
noncomputable section
namespace SupportingFramework
open SupportingConditions
theorem SupportingConditions.absHeight_eq_logHeight_div_finrank (K : BoundContext.HeightElimination) (a : K.F) : affineHeight3 a = Height.logHeight₁ a / Module.finrank ℚ K.F := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap, ← BoundContext.affineHeight_comp_embedding]
  exact congrArg BoundContext.algebraicTupleLogHeight (funext fun i => by fin_cases i <;> rfl)
theorem SupportingConditions.absHeight_mul_le2 (a b : AlgNumbers) : affineHeight3 (a * b) ≤ affineHeight3 a + affineHeight3 b := by
  have k (K : BoundContext.HeightElimination) (a b : K.F) : affineHeight3 (a * b : K.F) ≤ affineHeight3 a + affineHeight3 b := by
    rw [SupportingConditions.absHeight_eq_logHeight_div_finrank, SupportingConditions.absHeight_eq_logHeight_div_finrank, SupportingConditions.absHeight_eq_logHeight_div_finrank, ← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)
  exact k (.gen ![a, b]) ⟨a, BoundContext.HeightElimination.mem_gen2 ![a, b] 0⟩ ⟨b, BoundContext.HeightElimination.mem_gen2 ![a, b] 1⟩
theorem SupportingConditions.absHeight_zpow (a : AlgNumbers) (m : ℤ) : affineHeight3 (a ^ m) = m.natAbs * affineHeight3 a := by
  have p := SupportingConditions.absHeight_eq_logHeight_div_finrank (.gen ![a])
  exact (p (⟨a, BoundContext.HeightElimination.mem_gen2 ![a] 0⟩ ^ m)).trans (by rw [Height.logHeight₁_zpow, mul_div_assoc, ← p])
end SupportingFramework
