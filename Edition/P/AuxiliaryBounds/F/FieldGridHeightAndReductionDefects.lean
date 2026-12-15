/- Reading edition
Uses local data with empty support to obtain finite grid approximations and bounds the
height and weighted reduction defects of box sums.
-/

module
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.G.GridApproximationAndReductionBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

private def originLocalPointData : w.LocalPointData := ⟨∅, fun _ => ImportedChain.o, fun q => (w.stageFactor q).height_origin⟩

private theorem adjustedD_origin_eq_height (x : w.W.M.F) : w.adjustedD (originLocalPointData w) x = w.negativeDegreeIntegral x := by
  simp [LocalExpansionData.adjustedD, originLocalPointData]

theorem Setup2.exists_grid_approx_of_path {x : w.W.M.F} {R B e δ : ℝ} (hx : w.PathApproximation x R B e) (hδ : 0 < δ) :
    ∃ y : w.W.M.F, w.isFiniteBasic y ∧ GridBounded y δ (R + 2 * δ) ∧ w.negativeDegreeIntegral y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.mean2| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, hDy⟩ := hy₀.discretize hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, hDy⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold GridBounded
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem Setup2.box_height_and_reduction_bounds {y z : w.W.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (compatibility_of_successive_data : w.isFiniteBasic y)
    (hFixedPair : w.isFiniteBasic z) (hy : GridBounded y δ S) (hz : GridBounded z δ S) :
    w.negativeDegreeIntegral (y ⊞₂ z) ≤ w.negativeDegreeIntegral y + w.negativeDegreeIntegral z + w.supportedSet * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset (Place2 L), ∑ p ∈ s, w.reductionDefectTerm p y z S * w.logPrimeWeight p ≤
        w.negativeDegreeIntegral y + w.negativeDegreeIntegral z + w.supportedSet * S * Real.log (2 * S / δ)) ∧
      ∀ p : Place2 L, dist (w.restrictValue p (y ⊞₂ z)) (w.restrictValue p y ⊞₂ w.restrictValue p z) ^ 2 ≤ 8 * S * w.reductionDefectTerm p y z S := by
  have hS0 : 0 < S := hδ.trans_le hS
  have hSumBound : ∀ s : Finset (Place2 L), w.negativeDegreeIntegral (y ⊞₂ z) + ∑ p ∈ s, w.logPrimeWeight p * w.reductionDefectTerm p y z S ≤
      w.negativeDegreeIntegral y + w.negativeDegreeIntegral z + w.supportedSet * S * Real.log (2 * S / δ) := by
    intro s
    have h := w.reduction8.box y z δ S hδ hS compatibility_of_successive_data hFixedPair hy hz (originLocalPointData w) s (fun _ _ q hq => by simp [originLocalPointData] at hq)
    simpa only [adjustedD_origin_eq_height] using h
  refine ⟨?_, fun s => ?_, fun p => ?_⟩
  · simpa using hSumBound ∅
  · have h0 := Ext.height_nonneg30 w.toExt (Ext.is_finite_basic_box w.toExt compatibility_of_successive_data hFixedPair)
    have h1 := hSumBound s
    have h2 : ∑ p ∈ s, w.reductionDefectTerm p y z S * w.logPrimeWeight p = ∑ p ∈ s, w.logPrimeWeight p * w.reductionDefectTerm p y z S :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    linarith
  · have e := LocalExpansionData.reduce_add_defect_identity w.toLocalExpansionData p compatibility_of_successive_data hFixedPair hS0
    have i := LocalExpansionData.gram_centered_le_reduce w.toLocalExpansionData p y z
    linarith

end ZeroEstimates.Field.Quantitative2
