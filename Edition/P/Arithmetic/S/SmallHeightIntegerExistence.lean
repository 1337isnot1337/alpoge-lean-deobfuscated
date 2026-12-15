/- Reading edition
States the existence of nonzero algebraic integers of height linear in prescribed local
multiplicities and log discriminant, with controlled valuations at the selected finite
places.
-/

import P.Arithmetic.P.PrimitiveElementChartsAndApproximation
import P.Vojta.C.ChartRepresentationsAndHypersurfaceModels
import P.Arithmetic.E.ExplicitInequalitiesReduction

noncomputable section
namespace ArithmeticCore.GridBoundary
open AuxiliaryTheory MvPolynomial NumberField Height Module StatementData V V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def SmallHeightIntegerExistence : Prop := ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤
      C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def SmallUnitReduction : Prop := NumberFieldApproximationBounds → finitePlaceNormPowerStatement → SmallHeightIntegerExistence

end ArithmeticCore.GridBoundary
