/- Reading edition
Defines when a sequence grows at most like the cube root of an ultrafilter scale, proves
closure under monotone bounds, sums, and multiples, and deduces that size-log costs become
negligible after rescaling.
-/

module

public import P.Auxiliary.S.StageRepresentativePlaceConstruction
public import P.Auxiliary.B.BoundedLevelsAndHeightEstimates
public import P.Auxiliary.U.UltrafilterDimensionsAndShiftOverlap
public import P.Auxiliary.S.StageRepresentativeLatticeOperationsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace UltrafilterScale
variable {σ : UltrafilterScale} {m m' : ℕ → ℕ}
def CubicGrowthBound (σ : UltrafilterScale) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem eventually_one_le_scale (σ : UltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := by
  exact σ.tendstoAtTop.eventually_ge_atTop 1
theorem CubicGrowthBound.mono (h : σ.CubicGrowthBound m) (le : ∀ J, m' J ≤ m J) : σ.CubicGrowthBound m' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun J hIndexJ => le_trans (by gcongr; exact le J) hIndexJ⟩
theorem CubicGrowthBound.add (h : σ.CubicGrowthBound m) (h' : σ.CubicGrowthBound m') : σ.CubicGrowthBound fun J => m J + m' J := by
  exact ConeMatrices.UniformlyBounded.add h h'
theorem CubicGrowthBound.const_mul2 (h : σ.CubicGrowthBound m) (k : ℕ) : σ.CubicGrowthBound fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hIndexJ => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hIndexJ (by positivity)
theorem cubicGrowthBound_one (σ : UltrafilterScale) : σ.CubicGrowthBound fun _ => 1 := by
  exact ConeMatrices.cube_bounded_const σ 1
theorem CubicGrowthBound.tendsto_div_scale_of_sizeLogCost_bound (h : σ.CubicGrowthBound m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * sizeLogCost (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have hC := (StageRepresentative.tendsto_rank_error_div_zero h).const_mul |C|
  rw [mul_zero] at hC
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hf, ConeMatrices.eventually_scale_pos σ] with J hIndexJ pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, mul_div_assoc']
  gcongr
  exact hIndexJ.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (Nat.cast_nonneg _) (sizeLogCost_nonneg _)))
theorem CubicGrowthBound.tendsto_rank_error_div_zero (h : σ.CubicGrowthBound m) : Tendsto (fun J => sizeLogCost (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [ConeMatrices.UniformlyBounded.eventually_error_le_mul_scale h (half_pos hε), ConeMatrices.eventually_scale_pos σ] with J hIndexJ pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sizeLogCost_nonneg _) pos.le), div_lt_iff₀ pos]
  linarith [mul_pos hε pos]
end UltrafilterScale

namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale} {l : StageRepresentative A σ} {S : ℕ → A.M.Sub Unit}

theorem shift_sub_le_iff_importedBelow {hS : ∀ J, A.Generated (S J)} {ϑ : ℝ} :
    shift2 ϑ (sub2 S hS) ≤ l ↔ ImportedBelow σ S (fun J => rationalExp (σ.u J) ϑ • 1) l.S l.t := by
  exact le_iff_eventuallyBelow.trans (eventuallyBelow_reindex_left (S' := S) (t' := fun J => rationalExp (σ.u J) ϑ • 1)
    fun _ => Fintype.equivFin Unit)
variable {d : DegreeTheory A} (R : (rankStructure d σ).Real)
theorem tendsto_rationalVolume_join_shift (h : l.BoundedBelowByShift) (hS : ∀ J, A.Generated (S J)) (φ : ℝ) :
    Tendsto (fun J => d.rationalVolume (blockSum2 (l.S J) (S J))
      (Matrix.fromCols (l.t J) (rationalExp (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toMeasuredLattice.volume3 (R.U l ⊔ R.C.scale2 (-φ) (R.U (sub2 S hS))))) := by
  have lim := ((h.mono (le_join_left l (shift2 φ (sub2 S hS)))).U R).2.2
  have e : R.U (shift2 φ (sub2 S hS)) = R.C.scale2 (-φ) (R.U (sub2 S hS)) := R.shift4 φ _
  rw [realize_join R, e] at lim
  refine lim.congr fun J => congrArg (· / σ.u J) ((height_mk d J).trans ?_)
  refine height_reindex_eq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit))
    (generated_direct_sum (l.word J) (hS J)) (fun x => ?_) ?_
  · change _ ∧ _ ↔ _ ∧ _
    exact and_congr Iff.rfl mem_reindex
  · rintro k (a | u) <;> rfl
end StageRepresentative
end AuxiliaryTheory
