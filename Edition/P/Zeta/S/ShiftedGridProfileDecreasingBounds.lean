/- Reading edition
Shows that level-indexed profiles built from measurable bounded depth functions and grid
weight sums are decreasing, then normalizes shifted versions by 10r and checks they are at
most one and band-constant.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.E.EvaluationEquivarianceFacts
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.T.TripleGridProfileAndDigitBounds
public import P.Zeta.S.ShiftedProfilesAndInterpolationBounds
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ShiftedGridProfiles
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

variable {w : ZeroEstimates.Setup2}

open Classical in
theorem isDecreasingProfile_levelTable_apply {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) (i : Fin (m + 1)) :
    IsDecreasingProfile n (IsSaturated2.totalDegreeCutoffMonomialTable r m k d i) := by
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated2.totalDegreeCutoffMonomialTable
    exact (measurable_from_nat (f := fun e : ℕ => if (i : ℕ) + j < e then
      ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hdm
  · unfold IsSaturated2.totalDegreeCutoffMonomialTable
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - j) ≤ 5 * r + m)
    · exact zero_le'
  · unfold IsSaturated2.totalDegreeCutoffMonomialTable
    split_ifs with h1 h2
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - (j + 1)) ≤ 5 * r - k + (m - (i : ℕ) - j))
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold IsSaturated2.totalDegreeCutoffMonomialTable
    rw [if_neg (by have := hdn μ; omega)]
    rfl

theorem decreasingTable_levelTable {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) :
    IsDecreasingTable n (IsSaturated2.totalDegreeCutoffMonomialTable r m k d) := fun i => isDecreasingProfile_levelTable_apply hdm hdn i

theorem isDecreasingProfile_div_const {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0) :
    IsDecreasingProfile n (fun j μ => a j μ / c) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun j => ?_, ⟨B / c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (h1 j).mul_const _
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB j μ) zero_le'
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h3 j μ) zero_le'
  · funext μ
    simp [h4 j hj]

theorem decreasingTable_shifted_levelTable {r n : ℕ} (k : ℕ) (g : ExtendedGridPoint) {f : ℕ → ℕ} (hFLe6 : ∀ i, f i ≤ n) :
    IsDecreasingTable n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) :=
  IsSaturated2.decreasing_rows_shift (decreasingTable_levelTable (ConeApproximationAssembly.measurable_gridWeightSum g f) (ConeApproximationAssembly.gridWeightSum_le g hFLe6))

def normalizedShiftedProfile (r k : ℕ) (g : ExtendedGridPoint) (f : ℕ → ℕ) : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  fun α j μ => IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f)) α.2 j μ / (10 * r : ℝ≥0)

theorem isDecreasingProfile_normalizedShifted {r n : ℕ} (k : ℕ) (g : ExtendedGridPoint) {f : ℕ → ℕ} (hFLe6 : ∀ i, f i ≤ n) (α : Unit × Fin (r + 1)) :
    IsDecreasingProfile n (normalizedShiftedProfile r k g f α) := by
  exact isDecreasingProfile_div_const (decreasingTable_shifted_levelTable k g hFLe6 α.2) (10 * r : ℝ≥0)

theorem normalizedShiftedProfile_le_one {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : ExtendedGridPoint) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) (j : ℕ)
    (μ : ℝ) : normalizedShiftedProfile r k g f α j μ ≤ 1 := by
  have hPowerLowerBound : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have hEntryLeSixR : ∀ i j μ, IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    intro i j μ
    unfold IsSaturated2.totalDegreeCutoffMonomialTable
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (r - k - (i : ℕ) - j) ≤ 6 * r)
    · exact zero_le'
  have hCombinedEntryLeSixR : IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f)) α.2 j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    unfold IsSaturated2.shiftMonomialRows
    split_ifs
    · exact hEntryLeSixR _ _ _
    · exact zero_le'
  unfold normalizedShiftedProfile
  rw [div_le_one hPowerLowerBound]
  exact hCombinedEntryLeSixR.trans (by exact_mod_cast (by omega : 6 * r ≤ 10 * r))

theorem isBandConstant_normalizedShifted (r k : ℕ) (g : ExtendedGridPoint) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) : g.IsBandConstant (normalizedShiftedProfile r k g f α) := by
  constructor
  · intro m i hi μ hμ μ' hμ'
    unfold normalizedShiftedProfile IsSaturated2.shiftMonomialRows IsSaturated2.totalDegreeCutoffMonomialTable
    rw [ZetaTheory.TripleGridProfileHelpers.gridWeightSum_of_mem_cell g f hi hμ, ZetaTheory.TripleGridProfileHelpers.gridWeightSum_of_mem_cell g f hi hμ']
  · intro m μ hμ
    unfold normalizedShiftedProfile IsSaturated2.shiftMonomialRows IsSaturated2.totalDegreeCutoffMonomialTable
    rw [ZetaTheory.TripleGridProfileHelpers.gridWeightSum_of_not_mem_cells g f hμ]
    simp

theorem scaled_nodeFrameSum_normalizedShifted {r k n : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : ExtendedGridPoint) {f : ℕ → ℕ} (hFLe6 : ∀ i, f i ≤ n)
    (P : Nat.Primes) {E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    (10 * r : ℝ≥0) • GradedFlag.nodeFrameSum (w := w) P n (fun φ l => normalizedShiftedProfile r k g f (φ, l)) E (some 0) =
      conePrimeEval (w := w) n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P E := by
  have hPowerLowerBound : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold GradedFlag.nodeFrameSum conePrimeEval
  split_ifs with h7
  · have hUnitSum : ∀ u : Unit → (w.core P).W'.M.F, coneSum Finset.univ u = u () := by
      intro u
      unfold coneSum
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [MetricCone.box_zero]
    rw [hUnitSum]
    show (10 * r : ℝ≥0) • finiteShellPoint (w.sys P h7) n (fun l : Fin (r + 1) => normalizedShiftedProfile r k g f ((), l))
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
    rw [← ZeroEstimates.Cone.cone_sum_smul (S := w.sys P h7) (hA := fun l => isDecreasingProfile_normalizedShifted k g hFLe6 ((), l))
      (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    show (10 * r : ℝ≥0) * normalizedShiftedProfile r k g f ((), l) j μ = _
    unfold normalizedShiftedProfile
    exact mul_div_cancel₀ _ hPowerLowerBound
  · simp

theorem conePrimeEval_equivariant {r k n : ℕ} (g : ExtendedGridPoint) {f : ℕ → ℕ} (hFLe6 : ∀ i, f i ≤ n) (P : Nat.Primes) :
    Eqv (conePrimeEval (w := w) n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [conePrimeEval, dif_pos h]
    exact (ZeroEstimates.Cone.cone_sum_equivariant_polar (w.sys P h) (decreasingTable_shifted_levelTable k g hFLe6)).eqv γ _ (ConeApproximationAssembly.nondegenerate_unit_drop hE)
  · simp only [conePrimeEval, dif_neg h]
    first
    | exact action_zero γ
    | simp

theorem isDecreasingProfile_bandIndicator (g : ExtendedGridPoint) {f : ℕ → ℕ} {n : ℕ} (hFLe6 : ∀ i, f i ≤ n) : IsDecreasingProfile n (bandIndicatorProfile2 g f) := by
  exact ZetaTheory.TripleGridProfileHelpers.isDecreasingProfile_gridProfile g f hFLe6

theorem grid_indicator_le_one (g : ExtendedGridPoint) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : bandIndicatorProfile2 g f j μ ≤ 1 := by
  rw [ZetaTheory.TripleGridProfileHelpers.gridProfile_eq_boolIndicator]
  unfold IsSaturated2.indicator2
  split_ifs <;> simp

end ZetaTheory.Full2.ShiftedGridProfiles
