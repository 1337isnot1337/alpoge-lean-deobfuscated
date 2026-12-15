/- Reading edition
Assembles chart, measure, span and multiplicity hypotheses to derive the existence of
scaled automorphisms from a uniformizer, transferring derivation bounds along the cut out
cover.
-/

import P.GeometricBounds.J.JacobianTwistedSectionDimension
import P.GeometricBounds.B.BoundedSectionDimensionTransfer

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

theorem scaled_auto_groupoid_properties : ScaledAutoGroupoidOfPrerequisites := by
  intro sh subAux co rem ch cm n X _ U V J hU h
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  have hDerivMono : ∀ B, U.IsLogSumOfSquares B → V.IsLogSumOfSquares B := fun B ⟨r, W, hW, hB⟩ =>
    ⟨r, W, fun i => h.2.2.2.1 _ (hW i), fun x hx => hB x (omega_subset_of_scaled_auto h hx)⟩
  refine ⟨hV, hDerivMono, fun φ hφ => Submodule.span_mono hDerivMono hφ, fun X' _ π d hπ => ?_⟩
  obtain ⟨hπ', -, -, hm⟩ := hc X' π d hπ
  have r := CutOutTransfer.cutOut_of_leadingScaledAuto sh co ch cm hU h hπ
  exact ⟨hπ', fun f hf => r.holomorphic_restrict hf, hm, r.changeOfVariables, fun φ hφ => ⟨fun f hf => r.exists_lift_mul_jacobian sh rem hφ hf,
    fun f hf => r.exists_bounded_step_extension sh rem hφ hf, r.dim_weighted_sections_eq sh subAux rem hφ, r.dim_bounded_sections_eq sh subAux rem hφ⟩⟩

end ArithmeticCore.MilnorWood2.ChartCover2
