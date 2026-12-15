/- Reading edition
Computes the gram pairing of a ramp table point with the block filtration as an index sum
times the log inner product of the window indicator with itself.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.CoordinateModels.L.LowBlockFiltrationEstimates
public import P.CoordinateModels.W.WindowSchemeGeneratorCone
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.I.IndependentFlatConeBoxSums
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.ZeroEstimates.S.StepProfileSubtractionAndDistanceIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints.RampBlockGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem log_inner_smul_left (t : ℝ≥0) :
    logInner p (t • indicatorWeight U) (indicatorWeight U) = (t : ℝ) * logInner p (indicatorWeight U) (indicatorWeight U) := by
  unfold logInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem layered_digit_sum_window_one (hUI : U ⊆ admissibleWindow p) (E : SampleDomain → ZMod (p ^ 1)) :
    ZeroEstimates.layeredDigitSum S 1 (ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) E = S.G (indicatorWeight U) 1 1 E := by
  have hd := ZeroEstimates.Cone.digitDiff_truncated_const (p := p) (indicatorWeight U) 0 0
  have hc : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by
    simpa using ZeroEstimates.Cone.InterlacingWeights.cut_smul_conj_eq hUI (1 : ℝ≥0)
  simp only [if_pos rfl, hc] at hd
  rw [ZeroEstimates.Cone.layeredDigitSum_eq_boxSum, Finset.range_one, MixedLift.finsetBoxSum_singleton, hd]
  simp

theorem block_filtration_eq_constant_point (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    (v : IntegralProjectivePoint) :
    S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) = nodeShellPoint S 1 (fun _ => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) (digitIndex ι r) v := by
  classical
  have hst : ZeroEstimates.IsDecreasingProfile 1 (ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) :=
    ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [nodeShellPoint_of_constant_rows S (fun _ => hst) (fun _ => rfl) (digit_coords_nondegenerate (ι := ι)) v, LowBlockEstimates.block_element_low_eq_box_sum S hWithin4.pf (r + 1)]
  obtain ⟨ℒ, hFamilySpec, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (n := 1) (E := fun α ω => digitIndex ι r ω α) (digit_coords_nondegenerate (ι := ι))
  have hu : ∀ i < r + 1, (fun l : ℕ => S.G (indicatorWeight U) (0 + 1) (0 + 1) (coordForm ι (basisVector l : LevelVector p 0))) i ∈ ℒ := by
    intro i hi
    have h := hmem ⟨i, hi⟩ _ (ZeroEstimates.Cone.cone_layeredDigitSum S hst (E := fun ω => digitIndex ι r ω ⟨i, hi⟩))
    rw [layered_digit_sum_window_one S hUI] at h
    exact h
  refine (DigitPartitionGeometry.box_sum_range_eq_fin hFamilySpec hu).trans ?_
  unfold ZeroEstimates.Cone.coneSum2
  refine DigitPartitionGeometry.finsetBoxSum_congr fun α _ => ?_
  rw [layered_digit_sum_window_one S hUI]
  rfl

theorem gram_ramp_point_block (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) (v : IntegralProjectivePoint) :
    pairing2 (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v) (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) =
      (∑ i : Fin (r + 1), ((r : ℝ) - i)) * logInner p (indicatorWeight U) (indicatorWeight U) := by
  have hst : ZeroEstimates.IsDecreasingProfile 1 (ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) :=
    ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hb := decreasing_profiles_descending_family (p := p) (r := r) hW hUo hUI
  have hc : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by
    simpa using ZeroEstimates.Cone.InterlacingWeights.cut_smul_conj_eq hUI (1 : ℝ≥0)
  rw [block_filtration_eq_constant_point S hW hUo hUI hWithin4 v, gram_nodeShellPoint_same S hb (fun _ => hst) (digit_coords_nondegenerate (ι := ι)) v, tableGram,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : descendingProfileFamily r 1 (indicatorWeight U) i 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • indicatorWeight U := by
    funext μ
    simp [descendingProfileFamily, ZeroEstimates.Cone.prefixProfile, nsmul_eq_mul]
  have e1 : ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) 0 = indicatorWeight U := by
    simp [ZeroEstimates.Cone.prefixProfile]
  rw [ZeroEstimates.Cone.blockMinGram, Finset.sum_range_one, e0, e1, ZeroEstimates.Cone.InterlacingWeights.cut_smul_conj_eq hUI, hc,
    log_inner_smul_left]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints.RampBlockGram
