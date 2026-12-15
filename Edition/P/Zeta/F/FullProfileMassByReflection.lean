/- Reading edition
Reflects the indices of a finite double sum to cancel the correction terms and computes
the full profile mass as 5r(r + 1) times the indicator mass.
-/

module

public import P.Zeta.B.BoundedShiftInterpolationProfiles
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.Zeta.S.ShellPackageLowerBounds
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2.FullProfileMass
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.IsSaturated2

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem sum_range_tsub_eq_sum_range_reflected (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (r - (i + j)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (i + j + 1 - F) := by
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range F, (r - (i + j))) (r + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect (fun j => r - (r + 1 - 1 - i + j)) F]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  omega

private theorem sum_full_profile_weights (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j)) - (i + j + 1 - F)) =
      5 * r * (r + 1) * F := by
  have hB : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F,
      ((5 * r + (r - (i + j)) - (i + j + 1 - F)) + (i + j + 1 - F)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j))) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    omega
  simp only [Finset.sum_add_distrib] at hB
  rw [sum_range_tsub_eq_sum_range_reflected r F] at hB
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hB
  have h2 : (r + 1) * (F * (5 * r)) = 5 * r * (r + 1) * F := by ring
  omega

omit [Fact p.Prime] in
private theorem integrable_log_measure_of_bounded {g : ℝ → ℝ≥0} (hg : Measurable g) (C : ℝ≥0) (hC : ∀ μ, g μ ≤ C) :
    Integrable (fun μ => (g μ : ℝ)) (logMeasure p) := by
  refine (integrable_const (C : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
  · exact (measurable_coe_nnreal_real.comp hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, NNReal.abs_eq, NNReal.coe_le_coe]
    exact hC μ

omit [Fact p.Prime] in
private theorem window_cut_eq_of_shift_support {g : ℝ → ℝ≥0} (hf : AdmissibleBandProfile p n ϖ f) (hg : ∀ μ, f μ = 0 → g μ = 0) :
    ZeroEstimates.cut2 p g = g := by
  funext μ
  unfold ZeroEstimates.cut2
  by_cases h : μ ∈ admissibleWindow p
  · exact Set.indicator_of_mem h g
  · have h0 : f μ = 0 := hf.hSupport28 μ fun hμ => h (hf.intervalSubset hμ)
    simp [Set.indicator, h, hg μ h0]

theorem full_profile_mass_eq (hf : AdmissibleBandProfile p n ϖ f) : hCellDim p n (columnCutoffMonomialTable r f) = 5 * r * (r + 1) * ZeroEstimates.Cone.mass2 p n (indicator2 f) := by
  classical
  have hCoordsMeasurable : ∀ (i : Fin (r + 1)) (j : ℕ), Measurable (columnCutoffMonomialTable r f i j) := fun i j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then
      ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - k) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  have hIndicatorMeasurable : ∀ j : ℕ, Measurable (indicator2 f j) := fun j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then (1 : ℝ≥0) else 0)).comp hf.measurable
  have hCutCoordsEq : ∀ (i : Fin (r + 1)) (j : ℕ), ZeroEstimates.cut2 p (columnCutoffMonomialTable r f i j) = columnCutoffMonomialTable r f i j := fun i j =>
    window_cut_eq_of_shift_support hf fun μ h0 => by simp [columnCutoffMonomialTable, h0]
  have hCutIndicatorEq : ∀ j : ℕ, ZeroEstimates.cut2 p (indicator2 f j) = indicator2 f j := fun j =>
    window_cut_eq_of_shift_support hf fun μ h0 => by simp [indicator2, h0]
  have hCoordsIntegrable : ∀ (i : Fin (r + 1)) (j : ℕ), Integrable (fun μ => (columnCutoffMonomialTable r f i j μ : ℝ)) (logMeasure p) :=
    fun i j => integrable_log_measure_of_bounded (hCoordsMeasurable i j) (6 * r) fun μ => by
      unfold columnCutoffMonomialTable
      split_ifs
      · have : 5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast this
      · simp
  have hIndicatorIntegrable : ∀ j : ℕ, Integrable (fun μ => (indicator2 f j μ : ℝ)) (logMeasure p) :=
    fun j => integrable_log_measure_of_bounded (hIndicatorMeasurable j) 1 fun μ => by unfold indicator2; split_ifs <;> simp
  have hL : hCellDim p n (columnCutoffMonomialTable r f) =
      ∫ μ, ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n, (columnCutoffMonomialTable r f i j μ : ℝ) ∂logMeasure p := by
    simp only [hCellDim, ZeroEstimates.Cone.mass2, hCutCoordsEq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hCoordsIntegrable i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hCoordsIntegrable i j]
    rfl
  have hR : ZeroEstimates.Cone.mass2 p n (indicator2 f) =
      ∫ μ, ∑ j ∈ Finset.range n, (indicator2 f j μ : ℝ) ∂logMeasure p := by
    simp only [ZeroEstimates.Cone.mass2, hCutIndicatorEq]
    rw [integral_finsetSum _ fun j _ => hIndicatorIntegrable j]
    rfl
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  have hF : f μ ≤ n := hf.le μ
  have hCoordSumEq : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n, (columnCutoffMonomialTable r f i j μ : ℝ) =
      ((∑ j ∈ Finset.range (f μ), (5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ)) : ℕ) : ℝ) := by
    intro i
    rw [← Finset.sum_range_add_sum_Ico _ hF, Nat.cast_sum]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (columnCutoffMonomialTable r f i j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [columnCutoffMonomialTable, this]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < f μ := Finset.mem_range.mp hj
    simp only [columnCutoffMonomialTable, this, ↓reduceIte, NNReal.coe_natCast]
  have hG : ∑ j ∈ Finset.range n, (indicator2 f j μ : ℝ) = (f μ : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hF]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (indicator2 f j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [indicator2, this]
    rw [h0, add_zero]
    rw [Finset.sum_congr rfl fun j hj => (by simp [indicator2, Finset.mem_range.mp hj] : (indicator2 f j μ : ℝ) = 1)]
    simp
  simp only [hCoordSumEq, hG]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (f μ), (5 * r + (r - (i + j)) - (i + j + 1 - f μ))) (r + 1),
    sum_full_profile_weights r (f μ)]
  push_cast
  ring

end ZetaTheory.IsSaturated2.FullProfileMass
