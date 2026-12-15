/- Reading edition
Defines auxiliary propositions bounding log norms by degree times height, square-root
extensions of degree at most double, kernels of primitive lattice endomorphisms as cyclic,
and the estimate log(6x) ≤ 8x^(1/4).
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces
import P.AdditionalResults.J.JFunctionModularRelationSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.Bounds20

noncomputable section

def logNormHeightBound : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : F,
    Real.log ‖(x : ℂ)‖ ≤ (Module.finrank ℚ F : ℝ) * CyclicIsogenyBounds.affineHeight2 x

def sqrtExtensionDegree : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ r : ℂ, r ^ 2 ∈ F →
    ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ r ∈ F' ∧ FiniteDimensional ℚ F' ∧
      Module.finrank ℚ F' ≤ 2 * Module.finrank ℚ F

def cyclicEndoKernel : Prop :=
  ∀ (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), ModularUnlikelyIntersections.J.IsPrimitiveMatrix g → 0 < g.det →
    β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ →
    β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ →
      ∃ w : ℂ, ∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def logSixQuarticBound : Prop :=
  ∀ x : ℝ, 1 ≤ x → Real.log (6 * x) ≤ 8 * x ^ ((1 : ℝ) / 4)

end

end ModularUnlikelyIntersections.G.Bounds20
