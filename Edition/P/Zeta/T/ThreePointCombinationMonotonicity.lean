/- Reading edition
Checks that the point (0,1) is admissible for the shifts 1, 2, −1 and proves the
three-point combination is asymptotically monotone with slack 2 divided by the peak center
times level count.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.A.AsymptoticModulusStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

variable {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem admissiblePoint_threePoints : admissiblePoint threePoints (0, 1) := by
  unfold admissiblePoint threePoints
  decide

theorem asympMonotone_threePointCombination {q q' : ℕ} [NeZero q] [NeZero q'] {h : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (R₀ : ℕ)
    (Y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q)) {S' : ℝ}
    (hS : Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ S') :
    AsympMonotone (threePointCombination h q' R₀ Y) S' 2 (2 / (scaledHeight2 h * shiftedLevelCount β r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : (0 : ℝ) < (segmentDegree β r : ℝ) + 2 * r := by positivity
  have ht : 0 < scaledHeight2 h * shiftedLevelCount β r := by
    unfold scaledHeight2 shiftedLevelCount
    push_cast
    positivity
  have hEachTripleCondition : ∀ v : Fin 3, AsympMonotone (coordinateSetoid (some (threePoints v)) q' Y) S' 2 0 := by
    intro v
    have h1 := GradedFlag.asympMonotone_pushed (q' := fun _ : GridParameters Φ β r => q') (some (threePoints v)) (2 * r : ℝ≥0)
      (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) Y) hS
    have h2 := TransferCertificate.asympMonotone_smul3 ((shiftedLevelCount β r : ℝ≥0)⁻¹) h1
    unfold coordinateSetoid
    convert h2 using 1
    · unfold shiftedLevelCount
      push_cast
      field_simp
    · simp
  have hc := TransferCertificate.asympMonotone_saturated threePoints_injective admissiblePoint_threePoints (by norm_num)
    (t := Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r)) (by simpa using ht) R₀ hEachTripleCondition
  unfold threePointCombination
  convert hc using 1
  rw [Real.coe_toNNReal _ ht.le]
  ring

end ZetaTheory.SieveParams
