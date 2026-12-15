/- Reading edition
Shows that 10r times the shifted ramp profile equals the tangent profile of the cell level
function, that both are decreasing profiles, and derives the corresponding scaled frame
sum identity.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.P.PascalShiftMatrixAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.SaturationEstimates
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

variable {w : ZeroEstimates.Setup2}

section Estimates11

private theorem cell_index_unique2 {g : ExtendedGridPoint} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i) (hj : μ ∈ g.schemeTensor j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.schemeTensor a → μ ∈ g.schemeTensor b → False := by
    intro a b hab ha hb
    unfold ExtendedGridPoint.schemeTensor at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.etaPos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.betaPos.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

open Classical in
private theorem ten_r_mul_ramp_eq_tangent (g : ExtendedGridPoint) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (10 * r : ℝ≥0) * shiftedRampProfile g f r l j μ = IsSaturated2.columnCutoffMonomialTable r (gridWeightSum g f) l j μ := by
  have hPowerLowerBound : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold shiftedRampProfile IsSaturated2.columnCutoffMonomialTable gridWeightSum
  by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
    have hoff : ∀ i ∈ Finset.range g.K, i ≠ i₀ → μ ∉ g.schemeTensor i := fun i _ hNonzero hMem46 =>
      hNonzero (cell_index_unique2 hMem46 hμ₀)
    rw [Finset.sum_eq_single i₀ (fun i hi hNonzero => by
      split_ifs
      · rw [Set.indicator_of_notMem (hoff i hi hNonzero), _root_.smul_zero]
      · rfl) (fun h => absurd hi₀ h)]
    rw [Finset.sum_eq_single i₀ (fun i hi hNonzero => by rw [if_neg (hoff i hi hNonzero)]) (fun h => absurd hi₀ h)]
    rw [if_pos hμ₀]
    split_ifs with hj
    · rw [Set.indicator_of_mem hμ₀, Pi.one_apply, smul_eq_mul, mul_one, mul_div_cancel₀ _ hPowerLowerBound]
    · exact mul_zero _
  · push_neg at hμ
    have h0 : ∀ i ∈ Finset.range g.K, (if μ ∈ g.schemeTensor i then f i else 0) = 0 := fun i hi => by
      rw [if_neg (hμ i hi)]
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero (fun i hi => by
      split_ifs
      · rw [Set.indicator_of_notMem (hμ i hi), _root_.smul_zero]
      · rfl)]
    simp

open Classical in
private theorem tangentProfile_decreasing (g : ExtendedGridPoint) (f : ℕ → ℕ) {r n : ℕ} (hFLe9 : ∀ i, f i ≤ n) (l : Fin (r + 1)) :
    IsDecreasingProfile n (IsSaturated2.columnCutoffMonomialTable r (gridWeightSum g f) l) := by
  have hmeas : Measurable (gridWeightSum g f) := by
    unfold gridWeightSum
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (by unfold ExtendedGridPoint.schemeTensor; exact measurableSet_Ioc) measurable_const measurable_const
  have hle : ∀ μ, gridWeightSum g f μ ≤ n := by
    intro μ
    unfold gridWeightSum
    by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.schemeTensor i
    · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
      rw [Finset.sum_eq_single i₀ (fun i _ hNonzero => by
        rw [if_neg (fun hMem46 => hNonzero (cell_index_unique2 hMem46 hμ₀))]) (fun h => absurd hi₀ h), if_pos hμ₀]
      exact hFLe9 i₀
    · push_neg at hμ
      rw [Finset.sum_eq_zero fun i hi => by rw [if_neg (hμ i hi)]]
      exact Nat.zero_le _
  refine ⟨fun j => ?_, ⟨(6 * r : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated2.columnCutoffMonomialTable
    exact (measurable_from_nat (f := fun d : ℕ => if j < d then
      (((5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - d) : ℕ) : ℝ≥0)) else 0)).comp hmeas
  · unfold IsSaturated2.columnCutoffMonomialTable
    split_ifs
    · have : (5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - gridWeightSum g f μ) : ℕ) ≤ 6 * r := by omega
      exact_mod_cast this
    · exact zero_le'
  · unfold IsSaturated2.columnCutoffMonomialTable
    split_ifs with h1 h2
    · have : (5 * r + (r - ((l : ℕ) + (j + 1))) - ((l : ℕ) + (j + 1) + 1 - gridWeightSum g f μ) : ℕ) ≤
          5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - gridWeightSum g f μ) := by omega
      exact_mod_cast this
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold IsSaturated2.columnCutoffMonomialTable
    rw [if_neg (by have := hle μ; omega)]
    rfl

private theorem rampProfile_decreasing (g : ExtendedGridPoint) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (hFLe9 : ∀ i, f i ≤ n)
    (l : Fin (r + 1)) : IsDecreasingProfile n (shiftedRampProfile g f r l) := by
  have hPowerLowerBound : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have heq : shiftedRampProfile g f r l = fun j μ => (10 * r : ℝ≥0)⁻¹ * IsSaturated2.columnCutoffMonomialTable r (gridWeightSum g f) l j μ := by
    funext j μ
    rw [← ten_r_mul_ramp_eq_tangent g f hr l j μ, ← mul_assoc, inv_mul_cancel₀ hPowerLowerBound, one_mul]
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := tangentProfile_decreasing g f hFLe9 l
  rw [heq]
  refine ⟨fun j => (h1 j).const_mul _, ⟨(10 * r : ℝ≥0)⁻¹ * B, fun j μ => mul_le_mul_of_nonneg_left (hB j μ) zero_le'⟩,
    fun j μ => mul_le_mul_of_nonneg_left (h3 j μ) zero_le', fun j hj => ?_⟩
  funext μ
  show (10 * r : ℝ≥0)⁻¹ * IsSaturated2.columnCutoffMonomialTable r (gridWeightSum g f) l j μ = 0
  rw [h4 j hj]
  simp

end Estimates11

theorem nodeFrameSum_scaled_eq (g : ExtendedGridPoint) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (hFLe9 : ∀ i, f i ≤ n) (P : Nat.Primes)
    {E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    (10 * r : ℝ≥0) • GradedFlag.nodeFrameSum (w := w) P n (fun _ : Unit => fun l : Fin (r + 1) => shiftedRampProfile g f r l) E (some 0) =
      conePrimeEval (w := w) n (IsSaturated2.columnCutoffMonomialTable r (gridWeightSum g f)) P E := by
  unfold GradedFlag.nodeFrameSum conePrimeEval
  split_ifs with h7
  · have hUnitSum : ∀ u : Unit → (w.core P).W'.M.F, coneSum Finset.univ u = u () := by
      intro u
      unfold coneSum
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [MetricCone.box_zero]
    rw [hUnitSum]
    show (10 * r : ℝ≥0) • finiteShellPoint (w.sys P h7) n (fun l : Fin (r + 1) => shiftedRampProfile g f r l)
      (fun o l => E o ((), l)) 0 = _
    unfold finiteShellPoint
    have hZeroMatrix : (fun ω => binomialMatrix (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold binomialMatrix
      rw [ZetaTheory.ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]
    rw [hZeroMatrix]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : Uniform2 fun ω l => E ω ((), l) := Locality.nondegenerate_comp_equiv hE e
    rw [← ZeroEstimates.Cone.cone_sum_smul (S := w.sys P h7) (hA := fun l => rampProfile_decreasing g f hr hFLe9 l) (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    exact ten_r_mul_ramp_eq_tangent g f hr l j μ
  · simp

end ZetaTheory.Full2.SaturationEstimates
