/- Reading edition
Computes the cell indicator profiles pointwise, shows they are bounded decreasing profiles
and that compatibility survives scaling, then combines these with digit-sum bounds to
prove compatibility of the single-weight node family.
-/

module

public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.P.ProjectiveNodeInterpolation
public import P.Zeta.F.FibreInterpolationSymmetry
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.F.FilteredShiftedRadiusMonotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private lemma band_index_eq_of_mem2 {g : ExtendedGridPoint} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i) (hj : μ ∈ g.schemeTensor j) : i = j := by
  have key : ∀ {a b : ℕ}, μ ∈ g.schemeTensor a → μ ∈ g.schemeTensor b → a ≤ b := by
    intro a b ha hb
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at ha hb
    have h1 : g.β * Real.exp (a * g.η) < g.β * Real.exp ((b + 1) * g.η) := lt_of_lt_of_le ha.1 hb.2
    have h2 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.betaPos.le
    have h3 : (a : ℝ) * g.η < (b + 1) * g.η := Real.exp_lt_exp.mp h2
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.etaPos.le
    have h5 : a < b + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (key hi hj) (key hj hi)

private lemma bandProfile_eq_of_mem {g : ExtendedGridPoint} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.schemeTensor i₀)
    (j : ℕ) : bandIndicatorProfile2 g f j μ = if j < f i₀ then 1 else 0 := by
  unfold bandIndicatorProfile2
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ hNonzero
    have hn : μ ∉ g.schemeTensor i := fun h => hNonzero (band_index_eq_of_mem2 h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma bandProfile_eq_zero_of_not_mem {g : ExtendedGridPoint} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.schemeTensor i) (j : ℕ) :
    bandIndicatorProfile2 g f j μ = 0 := by
  unfold bandIndicatorProfile2
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma cellLevel_eq_of_mem {g : ExtendedGridPoint} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.schemeTensor i₀) :
    gridWeightSum g f μ = f i₀ := by
  unfold gridWeightSum
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ hNonzero
    have hn : μ ∉ g.schemeTensor i := fun h => hNonzero (band_index_eq_of_mem2 h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma cellLevel_eq_zero_of_not_mem {g : ExtendedGridPoint} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.schemeTensor i) :
    gridWeightSum g f μ = 0 := by
  unfold gridWeightSum
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma boolIndicator_cellLevel_eq_bandProfile (g : ExtendedGridPoint) (f : ℕ → ℕ) : IsSaturated2.indicator2 (gridWeightSum g f) = bandIndicatorProfile2 g f := by
  funext j μ
  by_cases h : ∃ i < g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [bandProfile_eq_of_mem hi₀ hμ, IsSaturated2.indicator2, cellLevel_eq_of_mem hi₀ hμ]
  · push Not at h
    rw [bandProfile_eq_zero_of_not_mem h, IsSaturated2.indicator2, cellLevel_eq_zero_of_not_mem h]
    simp

private lemma bandProfile_le_one (g : ExtendedGridPoint) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : bandIndicatorProfile2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [bandProfile_eq_of_mem hi₀ hμ]
    split_ifs <;> simp
  · push Not at h
    rw [bandProfile_eq_zero_of_not_mem h]
    exact zero_le_one

private lemma bandProfile_isDecreasingProfile (g : ExtendedGridPoint) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : IsDecreasingProfile n (bandIndicatorProfile2 g f) := by
  refine ⟨fun j => ?_, ⟨1, bandProfile_le_one g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold bandIndicatorProfile2
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.schemeTensor i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold bandIndicatorProfile2
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold bandIndicatorProfile2
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private lemma is_decreasing_profile_smul6 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0) : IsDecreasingProfile n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma compat_smul_of_scaled_models {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {sc : InfiniteDepthScaling} {τ' : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp ypOther : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    {e e' : ℝ} (c : ℝ≥0) (h : HasPrimewiseApproximation sc τ' y yp e) (hc : 1 ≤ c) (he : 0 ≤ e) (hee : (c : ℝ) * e ≤ e')
    (hyp : ∀ P ∈ sc.ω.S, ∀ E : SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n), Uniform2 E → c • yp P E = ypOther P E) :
    HasPrimewiseApproximation sc τ' (StructuralData.smul c y) ypOther e' := by
  intro X hX
  have hM := h X hX
  unfold PrimeWeights2.ForMostGoodPrimes at hM ⊢
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hee' : e ≤ e' := le_trans (by nlinarith) hee
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hee')
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE hτ
    have hd := hQ E hE hτ
    rw [← hyp P hP.1 E hE]
    show dist (w.A.restrictValue P (c • y.Y X)) ((w.core P).shiftIncrement (c • yp P E)) ≤ e'
    rw [ArithmeticModel.reduce_smul, Core.pushforward_smul, MetricCone.dist_smul_smul]
    exact le_trans (mul_le_mul_of_nonneg_left hd c.2) hee
  · intro P _ _
    exact sc.ω.nonneg P

private lemma thirty_digitSum_five_le_six {sc : InfiniteDepthScaling} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 30 * PrimePowerApproximation.lowDigitSum sc 5 ≤ 17 * PrimePowerApproximation.lowDigitSum sc 6 := by
  unfold PrimePowerApproximation.lowDigitSum
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  set x : ℝ := sc.T ^ (((729 : ℕ) : ℝ)⁻¹) with hxDef
  have hx0 : 0 < x := Real.rpow_pos_of_pos hTPos _
  have hXPowEqT : x ^ 729 = sc.T := Real.rpow_inv_natCast_pow hTPos.le (by norm_num)
  have h6 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = x⁻¹ := by
    rw [Real.rpow_neg hTPos.le, hxDef]
    norm_num
  have h5 : sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg hTPos.le, hxDef, ← Real.rpow_mul_natCast hTPos.le]
    norm_num
  rw [h5, h6]
  have hx2 : 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 729 < 2 ^ 729 := pow_lt_pow_left₀ hlt hx0.le (by norm_num)
    rw [hXPowEqT] at h1
    have h2 : (2 : ℝ) ^ 729 < 10 ^ 5000 :=
      calc (2 : ℝ) ^ 729 ≤ 10 ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ < 10 ^ 5000 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    exact absurd (lt_of_lt_of_le (h1.trans h2) hT) (lt_irrefl _)
  have hFourLeXSq : 4 ≤ x ^ 2 := by nlinarith
  have key : 30 * x ≤ 17 * x ^ 3 := by
    have hx3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hx3]
    nlinarith [mul_le_mul_of_nonneg_left hFourLeXSq hx0.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx0]
  linarith

private lemma intCast_ne_of_abs_sub_le_two {P : ℕ} (hP : 7 ≤ P) {a b : ℤ} (hab : a ≠ b) (h : |a - b| ≤ 2) :
    (a : ZMod P) ≠ (b : ZMod P) := by
  intro he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have hNonzero : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hle := Int.le_of_dvd hNonzero ((dvd_abs _ _).mpr he)
  rw [abs_sub_comm] at hle
  have : (7 : ℤ) ≤ P := by exact_mod_cast hP
  omega

private lemma nodeWeight_injective_fin_three {P : ℕ} (hP : 7 ≤ P) (a b : Fin 3)
    (h : IntegralProjectivePoint.weightLevelSet P (some ((![0, 1, 2] : Fin 3 → ℤ) a)) = IntegralProjectivePoint.weightLevelSet P (some ((![0, 1, 2] : Fin 3 → ℤ) b))) :
    a = b := by
  have h' := OnePoint.coe_injective h
  by_contra hab
  refine intCast_ne_of_abs_sub_le_two hP (three_injective.ne hab) ?_ h'
  fin_cases a <;> fin_cases b <;> simp

open Classical in
private lemma three_smul_fibreInterp_eq {w : ZeroEstimates.Setup2} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : ExtendedGridPoint) (f : ℕ → ℕ)
    (hFLe8 : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 E) :
    (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      fibreInterp (P : ℕ) (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (GradedFlag.nodeInterpValues (w := w) P n ![0, 1, 2] nodeChoices ϖ (fun i => nodeWeight (nodeChoices i)) (fun i => rootNodeWeight k (nodeChoices i))
          (fun _ _ => bandIndicatorProfile2 g f) E) (GradedFlag.projectivePoint2 (P : ℕ) (1, 0))) = hkLe4 (w := w) n ϖ m k g f P E := by
  have hSliceNondeg : Uniform2 (fun o (i : Fin (m + 1)) => E o ((), i)) := by
    let e : (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun x i => x ((), i), invFun := fun y a => y a.2,
        left_inv := fun x => by funext a; rfl, right_inv := fun y => rfl }
    exact hE.comp (uniform_fibers_equiv e)
  have hTripleSpec : ∀ i : Fin 3, GradedFlag.nodeInterpValues (w := w) P n ![0, 1, 2] nodeChoices ϖ (fun i => nodeWeight (nodeChoices i))
      (fun i => rootNodeWeight k (nodeChoices i)) (fun _ _ => bandIndicatorProfile2 g f) E
        (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      nodeShellPoint (w.sys P hP) n ((ϖ * nodeWeight (nodeChoices i)) • GradedFlag.weightedRowProfile (rootNodeWeight k (nodeChoices i)) (fun _ => bandIndicatorProfile2 g f) ())
        (fun o l => E o ((), l)) (nodeChoices i) := by
    intro i
    have hex : ∃ j, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
        IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) := ⟨i, rfl⟩
    unfold GradedFlag.nodeInterpValues
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [nodeWeight_injective_fin_three hP _ _ hex.choose_spec]
    unfold GradedFlag.nodeFrameSum
    rw [dite_eq_left_of_eq_true (eq_true hP), Finset.univ_unique, finsetBoxSum_singleton]
    have hT : IsDecreasingTable n (GradedFlag.weightedRowProfile (rootNodeWeight k (nodeChoices i)) (fun _ : Unit × Fin (m + 1) => bandIndicatorProfile2 g f) ()) :=
      fun l => is_decreasing_profile_smul6 (bandProfile_isDecreasingProfile g hFLe8) _
    rw [ProjectiveLineShells.windowTerm_smul (w.sys P hP) hT _ hSliceNondeg]
  have h3 : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc]
    norm_num
  rw [smul_smul, h3]
  unfold hkLe4
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  unfold IsSaturated2.normalizedThreePointFibreInterp
  refine congrArg (fun x => ϖ⁻¹ • x) ?_
  have hTripleImageEq : (Finset.univ.image fun i : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext x
    simp [IntegralProjectivePoint.weightLevelSet, Fin.exists_fin_succ, eq_comm]
  have hCoeffBound15 : GradedFlag.projectivePoint2 (P : ℕ) (1, 0) = OnePoint.infty := by simp [GradedFlag.projectivePoint2]
  have hn3 : IsSaturated2.threePoints (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    simp [IsSaturated2.threePoints, IntegralProjectivePoint.weightLevelSet]
  have h0 : IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by simp [IntegralProjectivePoint.weightLevelSet]
  rw [hTripleImageEq, hCoeffBound15, hn3, h0]
  refine GradedFlag.fibreInterp_node_relabel (P : ℕ) (by omega) _ _ ?_ ?_ ?_
  · have e2 : ((2 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) := by simp [IntegralProjectivePoint.weightLevelSet]
    have n1 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ IntegralProjectivePoint.weightLevelSet (P : ℕ) none := OnePoint.coe_ne_infty _
    have hNegNode : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (-2)) := by
      intro h
      have h' := OnePoint.coe_injective h
      exact intCast_ne_of_abs_sub_le_two hP (a := -1) (b := -2) (by norm_num) (by norm_num) (by simpa using h')
    rw [e2, hTripleSpec 2]
    simp only [IsSaturated2.threePointFun, n1, hNegNode, ↓reduceIte]
    have hSmulEq9 : (ϖ * nodeWeight (nodeChoices 2)) • GradedFlag.weightedRowProfile (rootNodeWeight k (nodeChoices 2)) (fun _ : Unit × Fin (m + 1) => bandIndicatorProfile2 g f) () =
        ϖ • IsSaturated2.weightedIndicatorTable (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (gridWeightSum g f) := by
      funext l j μ
      simp [GradedFlag.weightedRowProfile, IsSaturated2.weightedIndicatorTable, boolIndicator_cellLevel_eq_bandProfile, nodeChoices, nodeWeight, rootNodeWeight, smul_eq_mul, nsmul_eq_mul]
      ring
    exact hSmulEq9 ▸ rfl
  · have e1 : ((1 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) := by simp [IntegralProjectivePoint.weightLevelSet]
    have n1 : IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (-2)) ≠ IntegralProjectivePoint.weightLevelSet (P : ℕ) none := OnePoint.coe_ne_infty _
    have hNegNode : ((-2 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (-2)) := by simp [IntegralProjectivePoint.weightLevelSet]
    rw [e1, hTripleSpec 1]
    simp only [IsSaturated2.threePointFun, n1, hNegNode, ↓reduceIte]
    have hSmulEq9 : (ϖ * nodeWeight (nodeChoices 1)) • GradedFlag.weightedRowProfile (rootNodeWeight k (nodeChoices 1)) (fun _ : Unit × Fin (m + 1) => bandIndicatorProfile2 g f) () =
        ϖ • IsSaturated2.weightedIndicatorTable (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (gridWeightSum g f) := by
      funext l j μ
      simp [GradedFlag.weightedRowProfile, IsSaturated2.weightedIndicatorTable, boolIndicator_cellLevel_eq_bandProfile, nodeChoices, nodeWeight, rootNodeWeight, smul_eq_mul, nsmul_eq_mul]
      ring
    exact hSmulEq9 ▸ rfl
  · have e0 : ((0 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) := by simp [IntegralProjectivePoint.weightLevelSet]
    rw [e0, hTripleSpec 0]
    simp only [IsSaturated2.threePointFun, IntegralProjectivePoint.weightLevelSet, ↓reduceIte]
    have hSmulEq9 : (ϖ * nodeWeight (nodeChoices 0)) • GradedFlag.weightedRowProfile (rootNodeWeight k (nodeChoices 0)) (fun _ : Unit × Fin (m + 1) => bandIndicatorProfile2 g f) () =
        ϖ • IsSaturated2.weightedIndicatorTable (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) (gridWeightSum g f) := by
      funext l j μ
      simp [GradedFlag.weightedRowProfile, IsSaturated2.weightedIndicatorTable, boolIndicator_cellLevel_eq_bandProfile, nodeChoices, nodeWeight, rootNodeWeight, smul_eq_mul, nsmul_eq_mul]
      ring
    exact hSmulEq9 ▸ rfl

theorem single_weight_family_compat : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ J : w.VanishingWeights sc q (bandIndicatorProfile2 g f),
      HasPrimewiseApproximation sc (sc.τ / sc.T) (singleWeightNodeFamily m k J q' ϖ R) (hkLe4 sc.n ϖ m k g f) (20 * PrimePowerApproximation.lowDigitSum sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g hBalance hScaleCond hFourK hGPowLeLambda Θ r m k hm hAuxBound hrn hrAux hΘ hThetaLeT hNormY hBetaT hη ϖ i₀ hi₀ hϖ f hFLe8 hf R hRLower hRLeGFourth
    q q' _ _ hqScaledLe hLogBound28 hq' J
  obtain ⟨-, hK, hExpKEtaLeT, hBalanceBound, -⟩ := hBalance
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hFourK.1
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaSqLeTRoot : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T :=
      calc (Θ ^ 2) ^ 1000 = Θ ^ 2000 := by ring
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
        _ ≤ sc.T := hThetaLeT
    have h2 : ((Θ ^ 2) ^ 1000) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hmAddK : (m : ℝ) + k = r := by exact_mod_cast hAuxBound
  have hrs : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hm0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3s : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hβ : sc.T ^ 2 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by norm_num)) hBalanceBound
  have hOneLeExpIndexEta : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hBetaLeBetaMulExp : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.betaPos.le hOneLeExpIndexEta
  have hTLeVarpi : sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have hTLeTwoFifthsTSq : sc.T ≤ 2 / 5 * sc.T ^ 2 := by nlinarith
    linarith
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hIndexLeK : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (le_trans (Nat.le_add_right _ _) hi₀)
  have hExpIndexEtaLeT : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hIndexLeK g.etaPos.le)) hExpKEtaLeT
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hβ
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hVarpiLeG : (ϖ : ℝ) ≤ sc.G := by
    rw [hϖ]
    calc 2 / 5 * (g.β * Real.exp (i₀ * g.η)) ≤ g.β * sc.T := by
          have := mul_le_mul_of_nonneg_left hExpIndexEtaLeT g.betaPos.le
          have : 0 ≤ g.β * Real.exp (i₀ * g.η) := by positivity
          linarith
      _ ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ hOneLeBetaT (by norm_num)
      _ ≤ sc.G := hScaleCond
  have hGSqLe : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ hVarpiPos]
    linarith
  have hOneLeG : (1 : ℝ) ≤ sc.G := le_trans hOneLeT sc.threshold_le_half
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hGPowLeLambda
  have hMLeR : m ≤ r := by omega
  have hQ : (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h1 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) hMLeR
    have h2 : (m : ℝ) + 1 ≤ r + 1 := by linarith [(Nat.cast_le.mpr hMLeR : (m : ℝ) ≤ r)]
    have h3 : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q' : ℝ) * sc.T ^ 10)
    calc (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 = (3 ^ m * (m + 1)) * ((q' : ℝ) * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * ((q' : ℝ) * sc.T ^ 10) := h4
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hqScaledLe
  have hLogQLeTRoot : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q' by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hc : ∀ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) + m + rootNodeWeight k (nodeChoices i) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    fin_cases i <;> simp [nodeChoices, nodeWeight, rootNodeWeight] <;> linarith
  have hnd : ∀ (i : Fin 3) (u : ℤ), nodeChoices i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [nodeChoices] at h <;> subst h <;> norm_num
  have hCoeffBound15 : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hTripleBounds : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    all_goals simp; linarith
  have ho : ∀ i : Fin 3, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i)) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') (nodeChoices i)
      (rootNodeWeight k (nodeChoices i)) (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k (nodeChoices i)) fun _ => J)))
      ((R : ℝ) / (ϖ : ℝ)) (PrimePowerApproximation.lowDigitSum sc 5) := fun i =>
    ZetaTheory.SieveParams.FilteredShiftedMono.filteredShifted_mono_radius (GradedFlag.pushed_family_witt_filtered hFourK (nodeChoices i) (hnd i) (rootNodeWeight k (nodeChoices i)) (nodeWeight (nodeChoices i))
      (hc i) (fun _ => J) (fun _ => hq') (fun _ => hLogBound28) hnm) hGSqLe
  have h5 := GradedFlag.interpolated_family_full (w := w) (Φ := Unit) (r := m) hFourK three_injective (by norm_num) h3s hCoeffBound15 hTripleBounds ϖ hTLeVarpi hVarpiLeG
    R hRLeGFourth hΛ nodeChoices hnd (fun i => nodeWeight (nodeChoices i)) (fun i => rootNodeWeight k (nodeChoices i)) hc
    (g := fun _ _ => bandIndicatorProfile2 g f) (fun _ _ => bandProfile_isDecreasingProfile g hFLe8) (fun _ _ => bandProfile_le_one g f) hnm
    (Q := fun _ _ => q) (fun _ _ => hLogQLeTRoot) (Q' := fun _ => q') (fun _ _ => J) (fun _ _ _ => hQ) (fun _ => hq') ho
  have h6 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 ∧ 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; constructor <;> positivity
  refine compat_smul_of_scaled_models 3 h5 (by norm_num) (by linarith [h6.1, h6.2]) ?_ ?_
  · have := thirty_digitSum_five_le_six hFourK.1
    push_cast
    linarith [h6.1]
  · intro P hPMem E hE
    exact three_smul_fibreInterp_eq sc.n ϖ m k g f hFLe8 P (sc.ω.primeGe P hPMem) E hE

end ZetaTheory.Full2
