/- Reading edition
Bounds norms of partition elements built from digit index sets by √(2 log(YN)), uniformly
over all integer shifts.
-/

module
public import P.AuxiliaryBounds.S.ShiftedDigitResidueDecomposition
import P.PrimeCoordinates.I.IndependentModularCoordinateShears
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.AuxiliaryBounds.U.UniformCoordinateToolkit
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

open Locality EffectiveMixedShimuraModelForm.UniformCoordinates in
theorem partition_norms_le_sqrt_two_log {K : Type} [Field K] (W : EquivariantModel K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    norm2 (partitionValue W (restrictTo (sourceDigitIndices Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, norm2 (partitionValue W (shiftedDigitCombination Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      norm2 (indexElement W (sourceDigitIndices Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : SampleDomain → ZMod Y × ZMod N' × ZMod N' := fun o => (coord2 Y 0 o, coord2 N' 1 o, coord2 N' 2 o) with hV
  have hLocV : Loc V := by
    have h0 := (FiniteProbability.nondegenerate_coord (q := Y) (by omega) 0).1
    have h1 := (FiniteProbability.nondegenerate_coord (q := N') (by omega) 1).1
    have h2 := (FiniteProbability.nondegenerate_coord (q := N') (by omega) 2).1
    exact h0.pair2 (h1.pair2 h2)
  have hOneLeY : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have hEntropyVLe : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := entropy_le_log_card2 hLocV
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * N') = Real.log Y + Real.log N' :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg hOneLeY, Real.log_nonneg hN1]
  have hVPairCondition : determinedBy (restrictTo (sourceDigitIndices Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [sourceDigitIndices, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [FiniteProbability.coord_eq_digit_equiv (by omega), FiniteProbability.coord_eq_digit_equiv (by omega)] at h0
      exact (FiniteProbability.initialNodeLabel _ _).injective h0
    · rw [FiniteProbability.coord_eq_digit_equiv (by omega), FiniteProbability.coord_eq_digit_equiv (by omega)] at h1
      exact (FiniteProbability.initialNodeLabel _ _).injective h1
    · rw [FiniteProbability.coord_eq_digit_equiv (by omega), FiniteProbability.coord_eq_digit_equiv (by omega)] at h2
      exact (FiniteProbability.initialNodeLabel _ _).injective h2
  have hL : ∀ v : ℤ, determinedBy (shiftedDigitCombination Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [shiftedDigitCombination, packedDigitValue, digitDifference, lift2, h0, h1, h2]
  have hT : H (restrictTo (sourceDigitIndices Y N')) ≤ 2 * Real.log ((Y : ℝ) * N') := (entropy_le_of_measurable hLocV hVPairCondition).trans hEntropyVLe
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := normFromZero_partitionElement_sq (W := W) (loc_restrict (sourceDigitIndices Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))
  · have e := normFromZero_partitionElement_sq (W := W) (hLocV.of_determined (hL v))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (entropy_le_of_measurable hLocV (hL v)).trans hEntropyVLe))
  · have e := (indexElement_moments_and_norm_sq (W := W) (sourceDigitIndices Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))

end ZeroEstimates
