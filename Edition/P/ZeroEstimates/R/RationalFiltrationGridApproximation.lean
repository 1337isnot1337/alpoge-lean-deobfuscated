/- Reading edition
Approximates a supported rational filtration by a finite-basic grid-bounded filtration
avoiding a prescribed coordinate set while controlling its fixed-cone projection,
distance, height, and adjusted defect.
-/

module
public import P.ZeroEstimates.L.LocalWeightedSupportSum
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.ZeroEstimates.B.BoxEstimateHypotheses
public import P.ZeroEstimates.G.GridBoundedApproximation
public import P.ZeroEstimates.L.LocalPairingLipschitzAndPositivity
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_grid_approx_small_fixed_proj {supportedSet : ℝ} {m0 : ℕ} (hL : BoxEstimates h supportedSet m0) {y : h.W.M.F} {R B δ : ℝ} {I I₀ : Finset CoordSlot}
    (hy : h.IsRat y R B) (hI : SupportedOn I y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    ∃ (y' : h.W.M.F) (J : Finset CoordSlot), Disjoint J I₀ ∧ h.isFiniteBasic y' ∧ GridBounded y' δ (supportedSet * R + 2) ∧
      SupportedOn (I ∪ J) y' ∧ norm2 (fixedProj y') ≤ 3 * δ ∧ dist y' y ≤ supportedSet * norm2 (fixedProj y) + 3 * δ ∧
      h.integratedScore y' ≤ B + supportedSet * R * Real.log (2 * R / δ) ∧
      ∀ ν : h.LocalPointData, h.adjustedD ν y' ≤ h.adjustedD ν y + supportedSet * R * Real.log (2 * R / δ) +
        (supportedSet * norm2 (fixedProj y) + 3 * δ) * h.supportWeight ν := by
  obtain ⟨y₁, J, hBound, hI₁, hr₁, hd₁, hp₁, hThresholdSpec⟩ := hL.hMain23 y R B δ I I₀ hy hI hR hδ hδ1
  obtain ⟨w, hStruct, hMAux, hwI, hHtBound, hVariance⟩ :=
    ExtensionBounds2.exists_gridBounded_approx h.toExt (R' := supportedSet * R + 2) hδ hr₁.fin hr₁.range (by linarith) hI₁
  refine ⟨w, J, hBound, hStruct, hMAux, hwI, ?_, ?_, ?_, ?_⟩
  · have := EquivariantPartitions.norm_global_proj_le_add_dist w y₁
    linarith
  · have := dist_triangle w y₁ y
    linarith
  · have := hr₁.ht
    exact hHtBound.trans this
  · intro ν
    have hNuAux := supportWeight_nonneg h ν
    have hb := abs_sub_weighted_support_sum_le h ν w y₁
    have hAdjustedDW : h.adjustedD ν w = h.integratedScore w - weightedSum7 ν w := rfl
    have hAdjustedDY : h.adjustedD ν y₁ = h.integratedScore y₁ - weightedSum7 ν y₁ := rfl
    have hb' := (abs_le.mp hb).1
    have h1 : dist w y₁ * h.supportWeight ν ≤ 2 * δ * h.supportWeight ν :=
      mul_le_mul_of_nonneg_right hVariance hNuAux
    have h2 : dist y₁ y * h.supportWeight ν ≤ (supportedSet * norm2 (fixedProj y) + δ) * h.supportWeight ν :=
      mul_le_mul_of_nonneg_right hd₁ hNuAux
    have h3 := hThresholdSpec ν
    rw [hAdjustedDW]
    nlinarith

end ZeroEstimates.Field.Quantitative2.admissibleDefect
