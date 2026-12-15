/- Reading edition
Combines height discretization, box component estimates, auxiliary finiteness, and frame
value height bounds to obtain box estimates with an arbitrarily large constant.
-/

module
public import P.AuxiliaryBounds.N.NodeReductionThreshold
public import P.AuxiliaryBounds.E.EventualBoxDefectLowerBound
public import P.AuxiliaryBounds.E.ExtensionOfScalarsFiltrations
public import P.AuxiliaryBounds.R.ReductionDefectAndFiberNorms
public import P.AuxiliaryBounds.F.FrameValueHeightBoundExistence
public import P.AuxiliaryBounds.W.WidthBoundAssembly
public import P.AuxiliaryBounds.L.LocalExpansionDegreeBounds
public import P.AuxiliaryBounds.L.LocalPointDataEstimates
public import P.AuxiliaryBounds.A.AuxiliaryCellBoundExistence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_boxEstimates_large (c₀ : ℝ) : ∃ (supportedSet : ℝ) (m0 : ℕ), c₀ ≤ supportedSet ∧ BoxEstimates h supportedSet m0 := by
  obtain ⟨c1, h1⟩ := h.exists_discretizeHeightBound
  obtain ⟨c2, h2⟩ := h.box_estimate_of_components
  obtain ⟨finitenessConstant, h3⟩ := h.exists_frameValueHeightBound
  obtain ⟨slotLabels, h4⟩ := h.exists_towerSpanBound
  obtain ⟨widthFactor, h5⟩ := h.exists_widthBound
  obtain ⟨powerLower, hPowerLower⟩ := h.exists_nodeReductionBound
  obtain ⟨auxConstant, h7⟩ := h.exists_thresholdProjectionBound
  obtain ⟨boundConstant, hBoundConstant⟩ := h.exists_auxCellBound
  obtain ⟨growthConstant, hGrowth⟩ := h.exists_goodReductionBound
  obtain ⟨stageGainConstant, hStageGain⟩ := h.exists_idealCoverBound
  obtain ⟨statementConstant, hConstantStatement⟩ := h.exists_houseCoordComparable
  obtain ⟨m0, auxThreshold, hm0, h12⟩ := h.exists_shortGeneratorBound
  have hD : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have a0 := abs_nonneg c₀
  have ha := And.intro (And.intro (abs_nonneg c1) (abs_nonneg c2)) (And.intro (abs_nonneg finitenessConstant) (abs_nonneg slotLabels))
  have hb := And.intro (And.intro (abs_nonneg widthFactor) (abs_nonneg powerLower)) (And.intro (abs_nonneg auxConstant) (abs_nonneg boundConstant))
  have hc := And.intro (And.intro (abs_nonneg growthConstant) (abs_nonneg stageGainConstant)) (And.intro (abs_nonneg statementConstant) (abs_nonneg auxThreshold))
  obtain ⟨⟨a1, a2⟩, a3, hFinalA⟩ := ha
  obtain ⟨⟨hTwoPowIterLeAckFiveSucc, hAckFourIterLeAckSix⟩, a7, hAckSixIterLeAckEight⟩ := hb
  obtain ⟨⟨hNineAckIterLeGround, hIterLe⟩, hIterAux, hIter⟩ := hc
  set supportedSet : ℝ := 100 + Fintype.card h.D + m0 + |c₀| + (|c1| + |c2| + |finitenessConstant| + |slotLabels| + |widthFactor| + |powerLower| + |auxConstant| + |boundConstant| + |growthConstant| +
    |stageGainConstant| + |statementConstant| + |auxThreshold|) with hOneLeScale12
  refine ⟨supportedSet, m0, by linarith [le_abs_self c₀], ?_⟩
  exact
    { hundred := by linarith
      filtrationScore_le_genericInner := by linarith
      hMZeroPos3 := hm0
      initial_le := by linarith
      scaledPartitionFamily := h1 supportedSet (by linarith [le_abs_self c1])
      box := h2 supportedSet (by linarith [le_abs_self c2])
      hPositiveBound := h3 supportedSet (by linarith [le_abs_self finitenessConstant])
      towerSpan := h4 supportedSet (by linarith [le_abs_self slotLabels])
      nodeBound := h5  supportedSet (by linarith [le_abs_self widthFactor])
      node := hPowerLower supportedSet (by linarith [le_abs_self powerLower])
      hMain23 := h7 supportedSet (by linarith [le_abs_self auxConstant])
      localBound6 := hBoundConstant supportedSet (by linarith [le_abs_self boundConstant])
      goodReduction := hGrowth supportedSet (by linarith [le_abs_self growthConstant])
      cover := hStageGain supportedSet (by linarith [le_abs_self stageGainConstant])
      house := hConstantStatement supportedSet (by linarith [le_abs_self statementConstant])
      short := h12 supportedSet (by linarith [le_abs_self auxThreshold]) }

end LocalExpansionData

end ZeroEstimates.Field
