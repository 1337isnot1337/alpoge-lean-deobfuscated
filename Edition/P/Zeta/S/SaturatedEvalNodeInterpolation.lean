/- Reading edition
Evaluates the indicator of cell levels pointwise, proves injectivity of natural casts
below the modulus, and expresses the saturated prime evaluation through interpolation over
the three node values.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.P.ProjectiveNodeInterpolation
public import P.Zeta.F.FibreInterpolationSymmetry
public import P.Zeta.S.ShellPointTriangularInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.SaturationEstimates
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

variable {w : ZeroEstimates.Setup2}

private lemma band_index_eq_of_mem3 {g : ExtendedGridPoint} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i) (hj : μ ∈ g.schemeTensor j) : i = j := by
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

private lemma band_profile_apply_of_mem {g : ExtendedGridPoint} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.schemeTensor i₀)
    (j : ℕ) : bandIndicatorProfile2 g f j μ = if j < f i₀ then 1 else 0 := by
  unfold bandIndicatorProfile2
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ hNonzero
    have hn : μ ∉ g.schemeTensor i := fun h => hNonzero (band_index_eq_of_mem3 h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma band_profile_eq_zero_of_not_mem {g : ExtendedGridPoint} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.schemeTensor i) (j : ℕ) :
    bandIndicatorProfile2 g f j μ = 0 := by
  unfold bandIndicatorProfile2
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma band_height_eq_of_mem {g : ExtendedGridPoint} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.schemeTensor i₀) :
    gridWeightSum g f μ = f i₀ := by
  unfold gridWeightSum
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ hNonzero
    have hn : μ ∉ g.schemeTensor i := fun h => hNonzero (band_index_eq_of_mem3 h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma band_height_eq_zero_of_not_mem {g : ExtendedGridPoint} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.schemeTensor i) :
    gridWeightSum g f μ = 0 := by
  unfold gridWeightSum
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma boolIndicator_cellLevel_apply (g : ExtendedGridPoint) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    IsSaturated2.indicator2 (gridWeightSum g f) j μ = bandIndicatorProfile2 g f j μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [band_profile_apply_of_mem hi₀ hμ, IsSaturated2.indicator2, band_height_eq_of_mem hi₀ hμ]
  · push_neg at h
    rw [band_profile_eq_zero_of_not_mem h, IsSaturated2.indicator2, band_height_eq_zero_of_not_mem h]
    simp

private lemma band_profile_le_one (g : ExtendedGridPoint) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : bandIndicatorProfile2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [band_profile_apply_of_mem hi₀ hμ]
    split_ifs <;> simp
  · push_neg at h
    rw [band_profile_eq_zero_of_not_mem h]
    exact zero_le_one

private lemma is_decreasing_profile_band_indicator (g : ExtendedGridPoint) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : IsDecreasingProfile n (bandIndicatorProfile2 g f) := by
  refine ⟨fun j => ?_, ⟨1, band_profile_le_one g f⟩, fun j μ => ?_, fun j hj => ?_⟩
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

private lemma is_decreasing_profile_smul7 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0) : IsDecreasingProfile n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma natCast_inj_of_lt {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

open Classical in
theorem saturatedEval_eq_node_interp (g : ExtendedGridPoint) (f : ℕ → ℕ) {n : ℕ} (hFLe10 : ∀ i, f i ≤ n) (m k : ℕ) {ϖ : ℝ≥0} (hϖ : 0 < ϖ)
    (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    hkLe4 (w := w) n ϖ m k g f P E = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      fibreInterp (P : ℕ) (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (GradedFlag.nodeInterpValues (w := w) (r := m) P n (![0, 1, 2] : Fin 3 → ℤ) nodeChoices ϖ (fun i => nodeWeight (nodeChoices i))
          (fun i => rootNodeWeight k (nodeChoices i)) (fun _ _ => bandIndicatorProfile2 g f) E)
        (GradedFlag.projectivePoint2 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := hP
  set Z : SampleDomain → Fin (m + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with hZDef
  have hZNondeg : Uniform2 Z :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hE (Equiv.arrowCongr (Equiv.punitProd (Fin (m + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold hkLe4
  rw [dif_pos h7]
  unfold IsSaturated2.normalizedThreePointFibreInterp
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have hImageEq : (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, IntegralProjectivePoint.weightLevelSet, eq_comm]
  have hOneZeroEqInfty : GradedFlag.projectivePoint2 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [GradedFlag.projectivePoint2]
  have hn3 : IsSaturated2.threePoints (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold IsSaturated2.threePoints
    simp [IntegralProjectivePoint.weightLevelSet]
  have hSomeZeroEq : IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [IntegralProjectivePoint.weightLevelSet]
  have hch : ∀ j u : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [IntegralProjectivePoint.weightLevelSet, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := natCast_inj_of_lt (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have hFlagCond : ∀ u : Fin 3, GradedFlag.nodeInterpValues (w := w) (r := m) P n ![0, 1, 2] nodeChoices ϖ (fun i => nodeWeight (nodeChoices i))
      (fun i => rootNodeWeight k (nodeChoices i)) (fun _ _ => bandIndicatorProfile2 g f) E
      (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * nodeWeight (nodeChoices u)) • nodeShellPoint (w.sys P h7) n
        (GradedFlag.weightedRowProfile (r := m) (rootNodeWeight k (nodeChoices u)) (fun _ : Unit × Fin (m + 1) => bandIndicatorProfile2 g f) ()) Z
        (nodeChoices u) := by
    intro u
    have hex : ∃ i, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold GradedFlag.nodeInterpValues
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    unfold GradedFlag.nodeFrameSum
    rw [dif_pos h7, Finset.univ_unique, finsetBoxSum_singleton]
  have hNonzeroCoord : ∀ u : Fin 3, u ≠ 0 → ((ϖ * nodeWeight (nodeChoices u)) •
      GradedFlag.weightedRowProfile (r := m) (rootNodeWeight k (nodeChoices u)) (fun _ : Unit × Fin (m + 1) => bandIndicatorProfile2 g f) () : ProfileFamily m) =
      ϖ • IsSaturated2.weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) (gridWeightSum g f) := by
    intro u hu
    have hcu : nodeWeight (nodeChoices u) = 3 ∧ rootNodeWeight k (nodeChoices u) = 0 := by
      fin_cases u
      · exact absurd rfl hu
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [GradedFlag.weightedRowProfile, Pi.smul_apply, smul_eq_mul, IsSaturated2.weightedIndicatorTable, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, boolIndicator_cellLevel_apply, add_zero]
    push_cast
    try simp only [boolIndicator_cellLevel_apply]
    ring
  have hSmulFlagEq : ((ϖ * nodeWeight (nodeChoices 0)) •
      GradedFlag.weightedRowProfile (r := m) (rootNodeWeight k (nodeChoices 0)) (fun _ : Unit × Fin (m + 1) => bandIndicatorProfile2 g f) () : ProfileFamily m) =
      ϖ • IsSaturated2.weightedIndicatorTable (m := m) (fun i => 4 * (m - i + k)) (gridWeightSum g f) := by
    have hcu : nodeWeight (nodeChoices 0) = 4 ∧ rootNodeWeight k (nodeChoices 0) = k := ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [GradedFlag.weightedRowProfile, Pi.smul_apply, smul_eq_mul, IsSaturated2.weightedIndicatorTable, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, boolIndicator_cellLevel_apply]
    push_cast
    try simp only [boolIndicator_cellLevel_apply]
    ring
  have hT : ∀ u : Fin 3, IsDecreasingTable n
      (GradedFlag.weightedRowProfile (r := m) (rootNodeWeight k (nodeChoices u)) (fun _ : Unit × Fin (m + 1) => bandIndicatorProfile2 g f) ()) :=
    fun u i => is_decreasing_profile_smul7 (is_decreasing_profile_band_indicator g hFLe10) _
  have hNegOneNeNegTwo : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [hImageEq, hOneZeroEqInfty, GradedFlag.fibreInterp_node_relabel (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, hSomeZeroEq]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [IntegralProjectivePoint.weightLevelSet], hFlagCond 2, ← windowTerm_smul (w.sys P h7) (hT 2) _ hZNondeg, hNonzeroCoord 2 (by decide)]
    unfold IsSaturated2.threePointFun
    simp [IntegralProjectivePoint.weightLevelSet, hNegOneNeNegTwo]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [IntegralProjectivePoint.weightLevelSet], hFlagCond 1, ← windowTerm_smul (w.sys P h7) (hT 1) _ hZNondeg, hNonzeroCoord 1 (by decide)]
    unfold IsSaturated2.threePointFun
    simp [IntegralProjectivePoint.weightLevelSet]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [IntegralProjectivePoint.weightLevelSet], hFlagCond 0, ← windowTerm_smul (w.sys P h7) (hT 0) _ hZNondeg, hSmulFlagEq]
    unfold IsSaturated2.threePointFun
    simp [IntegralProjectivePoint.weightLevelSet]
    rfl

end ZetaTheory.Full2.SaturationEstimates
