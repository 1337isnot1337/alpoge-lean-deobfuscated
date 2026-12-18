/- Reading edition
Outside the primes where the local map value exceeds the threshold, bounds the box sum
distance, the distance loss, and the pairing increase by the step error. The exceptional
primes fit the degree error budget. Warning: `hy2Step` names the second component of the
bounded step data for the second point. It is not a less-or-equal proof.
-/

import P.ExplicitBounds.P.PrimeBlockTowerApproximation
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.S.SummedFiltrationCertificates
import P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

def filtrationReductionBounds : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (y y' : A.M.F), S.IsBoundedFiniteIntegerStep y → S.IsBoundedFiniteIntegerStep y' →
    S.HoldsOutsideExceptions S.degreeErrorBudget fun P => A.localBoxDefect P y y' ≤ S.η ∧
      dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ S.stepApproximationError ∧
      dist y y' ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') + S.stepApproximationError ∧
      pairing2 (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ pairing2 y y' + S.stepApproximationError ^ 2 / 2

theorem filtration_reduction_bounds : filtrationReductionBounds := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨hyFinite, ly, hyDegBound⟩ := hy
  obtain ⟨hy2Finite, hy2Step, hy2DegBound⟩ := hy'
  set B : Finset Nat.Primes := S.candidatePrimes.filter fun P => S.η < A.localBoxDefect P y y'
  have hsum := ScaleAssembly.height_add_le d S.degreeEstimates S.oneLeQuarterRootScale hyFinite hy2Finite ly hy2Step B
  have hD0 := d.D_nonneg (hyFinite.box hy2Finite)
  have hη := S.etaPos
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.localBoxDefect P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := PrimeBlockPartition.half_le_log_prime P.2
    nlinarith
  refine ⟨B, ?_, fun P hP hPNot => ?_⟩
  · unfold PrimeFrameData.degreeErrorBudget
    rw [le_div_iff₀ hη]
    nlinarith
  have hc : A.localBoxDefect P y y' ≤ S.η := not_lt.1 fun h => hPNot (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.reduce_dist_sq_and_inner_le one_pos hyFinite hy2Finite (grid_bounded_one_iff_integer_step.2 ly) (grid_bounded_one_iff_integer_step.2 hy2Step) P
  have c0 := ArithmeticModel.localBoxDefect_nonneg P y y'
  have hNonneg : 0 ≤ 8 * (S.quarterRootScale : ℝ) * S.η := by positivity
  have hSqrtSq : S.stepApproximationError ^ 2 = 8 * (S.quarterRootScale : ℝ) * S.η := Real.sq_sqrt hNonneg
  have hSqrtNonneg : 0 ≤ S.stepApproximationError := Real.sqrt_nonneg _
  have key : 8 * (S.quarterRootScale : ℝ) * A.localBoxDefect P y y' ≤ 8 * (S.quarterRootScale : ℝ) * S.η := by gcongr
  simp only [MetricCone.pairing2, ArithmeticModel.norm_reduce] at h2
  have d0 := dist_nonneg (x := A.reduceFiltration P y) (y := A.reduceFiltration P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') ^ 2 + S.stepApproximationError ^ 2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 hSqrtNonneg]
  · simp only [MetricCone.pairing2, ArithmeticModel.norm_reduce]
    nlinarith

end ArithBounds.TowerApproximation2
