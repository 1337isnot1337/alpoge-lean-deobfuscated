/- Reading edition
Defines `tripleGridProfile` with `prefixGridProfile` at coordinate `0` and `suffixGridProfile` at
coordinates `1` and `2`, and identifies its scaled flag evaluation in
`grid_eval_eq_scaled_three_point`. The cells `g.schemeTensor i` are pairwise disjoint,
`gridWeightSum` has indicator and bound forms, and `bandIndicatorProfile2 g f` is a decreasing
profile. It also proves power and low-digit-sum inequalities, scalar closure of decreasing profiles,
and that each `tripleGridProfile` coordinate is zero or a prefix or suffix profile. Warnings:
`g.schemeTensor` is a shell set, not a tensor, and `hZNondeg` states `Uniform2 Z`.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.P.ProjectiveNodeInterpolation
public import P.Zeta.F.FibreInterpolationSymmetry
public import P.Zeta.B.BinomialExtractionAndProfileShifts
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.F.FilteredShiftedRadiusMonotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.TripleGridProfileHelpers
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

def tripleGridProfile (g : ExtendedGridPoint) (f : ℕ → ℕ) (r m k : ℕ) : Fin 3 → Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  Fin.cons (fun α => prefixGridProfile g f r m α) fun _ => fun α => suffixGridProfile g f r k α

theorem tripleGridProfile_zero (g : ExtendedGridPoint) (f : ℕ → ℕ) (r m k : ℕ) :
    tripleGridProfile g f r m k 0 = fun α => prefixGridProfile g f r m α := rfl

theorem tripleGridProfile_one (g : ExtendedGridPoint) (f : ℕ → ℕ) (r m k : ℕ) :
    tripleGridProfile g f r m k 1 = fun α => suffixGridProfile g f r k α := rfl

theorem tripleGridProfile_two (g : ExtendedGridPoint) (f : ℕ → ℕ) (r m k : ℕ) :
    tripleGridProfile g f r m k 2 = fun α => suffixGridProfile g f r k α := rfl

theorem eq_of_natCast_zmod_eq {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem isDecreasingProfile_smul9 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := ha
  refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_,
    fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
  · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]

open Classical in
theorem grid_eval_eq_scaled_three_point {w : ZeroEstimates.Setup2} {g : ExtendedGridPoint} {f : ℕ → ℕ} {n r m k : ℕ} (hMKLe : m + k = r) (hn : 1 ≤ n)
    {ϖ : ℝ≥0} (hϖ : ϖ ≠ 0) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (hRLtP : r < (P : ℕ))
    (hSaturated4 : IsSaturated2.AdmissibleBandProfile (P : ℕ) n ϖ (gridWeightSum g f)) (hIndicatorEq3 : ∀ j μ, bandIndicatorProfile2 g f j μ = IsSaturated2.indicator2 (gridWeightSum g f) j μ)
    (hst : ∀ i α, IsDecreasingProfile n (tripleGridProfile g f r m k i α))
    (E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 E) :
    hkLe4 n ϖ m k g f P (restrictCoordSlice k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
            fibreInterp (P : ℕ) (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
              (GradedFlag.nodeInterpValues (w := w) P n ![0, 1, 2] nodeChoices ϖ (fun i => nodeWeight (nodeChoices i)) 0 (tripleGridProfile g f r m k) E)
              (GradedFlag.projectivePoint2 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set Z : SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with hZEq
  have hZNondeg : Uniform2 Z :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hE (Equiv.arrowCongr (Equiv.punitProd (Fin (r + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold hkLe4
  rw [dif_pos h7]
  have hsub := IsSaturated2.interp_extraction_eq_shifted_interp (w.sys P h7) w.uniform_zilber_pink_of_reduction hRLtP hn hSaturated4 hMKLe hZNondeg (ϖ := ϖ)
  rw [show (fun o (i : Fin (m + 1)) => restrictCoordSlice k m E o ((), i)) = fun ω => IsSaturated2.sub2 r k m (Z ω) from rfl, hsub]
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have hImageEq : (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)), ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, IntegralProjectivePoint.weightLevelSet, eq_comm]
  have hOneZeroEqInfty : GradedFlag.projectivePoint2 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [GradedFlag.projectivePoint2]
  have hn3 : IsSaturated2.threePoints (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold IsSaturated2.threePoints
    simp [IntegralProjectivePoint.weightLevelSet]
  have h0 : IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [IntegralProjectivePoint.weightLevelSet]
  have hch : ∀ j u : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [IntegralProjectivePoint.weightLevelSet, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := eq_of_natCast_zmod_eq (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have hGradedFlagAtZero : ∀ u : Fin 3, GradedFlag.nodeInterpValues (w := w) P n ![0, 1, 2] nodeChoices ϖ (fun i => nodeWeight (nodeChoices i)) 0
      (tripleGridProfile g f r m k) E (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * nodeWeight (nodeChoices u)) • nodeShellPoint (w.sys P h7) n (GradedFlag.weightedRowProfile 0 (tripleGridProfile g f r m k u) ()) Z (nodeChoices u) := by
    intro u
    have hex : ∃ i, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold GradedFlag.nodeInterpValues
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    simp only [Pi.zero_apply]
    unfold GradedFlag.nodeFrameSum
    rw [dif_pos h7, Finset.univ_unique, finsetBoxSum_singleton]
  have hSmulAtNonzero : ∀ u : Fin 3, u ≠ 0 → ((ϖ * nodeWeight (nodeChoices u)) • GradedFlag.weightedRowProfile (r := r) 0 (tripleGridProfile g f r m k u) () :
      ProfileFamily r) = IsSaturated2.shiftMonomialRows r k (ϖ • IsSaturated2.weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) (gridWeightSum g f)) := by
    intro u hu
    funext i j μ
    have hi := i.isLt
    have hu' : tripleGridProfile g f r m k u = fun α => suffixGridProfile g f r k α := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    have hcu : nodeWeight (nodeChoices u) = 3 := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    rw [hu', hcu]
    · by_cases hik : (i : ℕ) < k
      · have h1 : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m) := fun h => by omega
        simp only [GradedFlag.weightedRowProfile, Pi.smul_apply, smul_eq_mul, suffixGridProfile, if_pos hik, IsSaturated2.shiftMonomialRows, dif_neg h1,
          Pi.zero_apply, mul_zero]
      · have h1 : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m := ⟨by omega, by omega⟩
        simp only [GradedFlag.weightedRowProfile, Pi.smul_apply, smul_eq_mul, suffixGridProfile, if_neg hik, IsSaturated2.shiftMonomialRows, dif_pos h1,
          IsSaturated2.weightedIndicatorTable, nsmul_eq_mul, hIndicatorEq3, add_zero]
        rw [show m - ((i : ℕ) - k) = r - (i : ℕ) by omega]
        simp
        push_cast
        ring
  have hSmulAtZeroEq : ((ϖ * nodeWeight (nodeChoices 0)) • GradedFlag.weightedRowProfile (r := r) 0 (tripleGridProfile g f r m k 0) () : ProfileFamily r) =
      ϖ • IsSaturated2.weightedIndicatorTable (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) (gridWeightSum g f) := by
    funext i j μ
    simp only [tripleGridProfile_zero]
    by_cases hIndexLeM : (i : ℕ) ≤ m
    · simp only [GradedFlag.weightedRowProfile, Pi.smul_apply, smul_eq_mul, prefixGridProfile, if_neg (not_lt.mpr hIndexLeM), if_pos hIndexLeM,
        IsSaturated2.weightedIndicatorTable, nsmul_eq_mul, hIndicatorEq3, add_zero, nodeWeight, nodeChoices]
      simp
      push_cast
      ring
    · have hmi : m < (i : ℕ) := by omega
      simp only [GradedFlag.weightedRowProfile, Pi.smul_apply, smul_eq_mul, prefixGridProfile, if_pos hmi, if_neg hIndexLeM,
        IsSaturated2.weightedIndicatorTable, Pi.zero_apply, mul_zero, zero_smul]
  have hT : ∀ u : Fin 3, IsDecreasingTable n (GradedFlag.weightedRowProfile (r := r) 0 (tripleGridProfile g f r m k u) ()) :=
    fun u i => isDecreasingProfile_smul9 (hst u ((), i)) _
  have hNegOneNeNegTwo : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [hImageEq, hOneZeroEqInfty, GradedFlag.fibreInterp_node_relabel (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h0]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [IntegralProjectivePoint.weightLevelSet], hGradedFlagAtZero 2, ← windowTerm_smul (w.sys P h7) (hT 2) _ hZNondeg, hSmulAtNonzero 2 (by decide)]
    unfold IsSaturated2.threePointFun
    simp [IntegralProjectivePoint.weightLevelSet, hNegOneNeNegTwo]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [IntegralProjectivePoint.weightLevelSet], hGradedFlagAtZero 1, ← windowTerm_smul (w.sys P h7) (hT 1) _ hZNondeg, hSmulAtNonzero 1 (by decide)]
    unfold IsSaturated2.threePointFun
    simp [IntegralProjectivePoint.weightLevelSet]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [IntegralProjectivePoint.weightLevelSet], hGradedFlagAtZero 0, ← windowTerm_smul (w.sys P h7) (hT 0) _ hZNondeg, hSmulAtZeroEq]
    unfold IsSaturated2.threePointFun
    simp [IntegralProjectivePoint.weightLevelSet]
    rfl


theorem cube_le_rpow_one_thousandth {Θ T : ℝ} (hΘ : 0 ≤ Θ) (h : Θ ^ 3000 ≤ T) : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have h1 : (Θ ^ 3) ^ (1000 : ℕ) ≤ T := by rw [← pow_mul]; simpa using h
  calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = T ^ (1 / 1000 : ℝ) := by norm_num

theorem lowDigitSum_five_le_half_six (sc : InfiniteDepthScaling) (h2 : 2 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 / 2 := by
  have hTPos : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hOneLeT : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hsplit : PrimePowerApproximation.lowDigitSum sc 5 = PrimePowerApproximation.lowDigitSum sc 6 * (sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6))⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg hTPos.le, ← Real.rpow_add hTPos]
    congr 1
    ring
  have hTwoLeTPowDiff : 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6) :=
    h2.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  rw [hsplit, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hLowDigitSumNonneg
  exact inv_anti₀ (by norm_num) hTwoLeTPowDiff

theorem ten_thousand_mul_le_rpow {Θ T : ℝ} (hΘ : 100 ≤ Θ) (h : Θ ^ 3000 ≤ T) : 10000 * Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h3 := cube_le_rpow_one_thousandth (by linarith) h
  have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := by nlinarith
  have h4 : Θ ^ 3 = Θ ^ 2 * Θ := by ring
  nlinarith

theorem grid_cell_disjoint (g : ExtendedGridPoint) {i j : ℕ} (h : i ≠ j) : Disjoint (g.schemeTensor i) (g.schemeTensor j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro μ h1 h2
  simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at h1 h2
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    apply mul_le_mul_of_nonneg_left _ g.betaPos.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hij' g.etaPos.le
  linarith [h1.2, h2.1]

theorem gridWeightSum_of_mem_cell (g : ExtendedGridPoint) (f : ℕ → ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.schemeTensor i₀) : gridWeightSum g f μ = f i₀ := by
  classical
  unfold gridWeightSum
  rw [Finset.sum_eq_single i₀ (fun i _ hNonzero => by
      have hni : μ ∉ g.schemeTensor i := fun h => Set.disjoint_left.mp (grid_cell_disjoint g hNonzero) h hμ
      simp [hni])
    (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
  simp [hμ]

theorem gridWeightSum_of_not_mem_cells (g : ExtendedGridPoint) (f : ℕ → ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.schemeTensor i) :
    gridWeightSum g f μ = 0 := by
  classical
  unfold gridWeightSum
  exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem gridProfile_eq_boolIndicator (g : ExtendedGridPoint) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    bandIndicatorProfile2 g f j μ = IsSaturated2.indicator2 (gridWeightSum g f) j μ := by
  classical
  by_cases h : ∃ i₀ < g.K, μ ∈ g.schemeTensor i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [IsSaturated2.indicator2, gridWeightSum_of_mem_cell g f hi₀ hμ]
    unfold bandIndicatorProfile2
    rw [Finset.sum_eq_single i₀ (fun i _ hNonzero => by
        have hni : μ ∉ g.schemeTensor i := fun h => Set.disjoint_left.mp (grid_cell_disjoint g hNonzero) h hμ
        simp [hni])
      (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
    simp [hμ]
  · simp only [not_exists, not_and] at h
    rw [IsSaturated2.indicator2, gridWeightSum_of_not_mem_cells g f h]
    unfold bandIndicatorProfile2
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem gridWeightSum_le2 (g : ExtendedGridPoint) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) (μ : ℝ) :
    gridWeightSum g f μ ≤ N := by
  by_cases h : ∃ i₀ < g.K, μ ∈ g.schemeTensor i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [gridWeightSum_of_mem_cell g f hi₀ hμ]
    exact hf i₀
  · simp only [not_exists, not_and] at h
    rw [gridWeightSum_of_not_mem_cells g f h]
    exact Nat.zero_le _

theorem isDecreasingProfile_gridProfile (g : ExtendedGridPoint) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) : IsDecreasingProfile N (bandIndicatorProfile2 g f) := by
  classical
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold bandIndicatorProfile2
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < f i
    · simp only [hc, ↓reduceIte]
      exact measurable_one.indicator measurableSet_Ioc
    · simp only [hc, ↓reduceIte]
      exact measurable_const
  · rw [gridProfile_eq_boolIndicator]
    unfold IsSaturated2.indicator2
    split_ifs <;> simp
  · rw [gridProfile_eq_boolIndicator, gridProfile_eq_boolIndicator]
    unfold IsSaturated2.indicator2
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · funext μ
    rw [gridProfile_eq_boolIndicator]
    unfold IsSaturated2.indicator2
    have := gridWeightSum_le2 g f hf μ
    simp [show ¬ j < gridWeightSum g f μ by omega]

theorem tripleGridProfile_eq_zero_or_profile (g : ExtendedGridPoint) (f : ℕ → ℕ) (r m k : ℕ) (i : Fin 3) (α : Unit × Fin (r + 1)) :
    tripleGridProfile g f r m k i α = 0 ∨ tripleGridProfile g f r m k i α = bandIndicatorProfile2 g f := by
  fin_cases i
  · show prefixGridProfile g f r m α = 0 ∨ prefixGridProfile g f r m α = bandIndicatorProfile2 g f
    unfold prefixGridProfile
    split_ifs <;> simp
  · show suffixGridProfile g f r k α = 0 ∨ suffixGridProfile g f r k α = bandIndicatorProfile2 g f
    unfold suffixGridProfile
    split_ifs <;> simp
  · show suffixGridProfile g f r k α = 0 ∨ suffixGridProfile g f r k α = bandIndicatorProfile2 g f
    unfold suffixGridProfile
    split_ifs <;> simp

end ZetaTheory.TripleGridProfileHelpers
