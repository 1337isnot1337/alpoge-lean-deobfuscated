/- Reading edition
Combines block Gram identities with a measurable partition on which profile gaps are
proportional to the argument to construct a finite degree projective filtration.
-/

module
public import P.ZeroEstimates.A.AveragedProjectiveFiltrationAssembly
public import P.ZeroEstimates.P.ProfileSuperpositionAndGramFormulas
public import P.ZeroEstimates.C.CombinedProfileStepDecomposition
public import P.ZeroEstimates.C.ConeGramSuperadditivityAndOrthogonalSum
public import P.ZeroEstimates.L.LogInnerLinearityAndAdmissibleSums
public import P.ZeroEstimates.S.StabilizerInvarianceOfLayeredSums
public import P.ZeroEstimates.M.MergedProfileInterlacingAndDiscrepancy
public import P.ZeroEstimates.W.WindowIndicatorProfilesAndGramLinearity
public import P.ZeroEstimates.F.FibreInterpolationGramEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]


private theorem blockMinGram_comm (f g : ℕ → ℝ → ℝ≥0) : blockMinGram p n f g = blockMinGram p n g f := by
  unfold blockMinGram
  exact Finset.sum_congr rfl fun i _ => WindowConstruction2.logInner_comm _ _

private theorem blockMinGram_linear_right {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℕ → ℝ → ℝ≥0)
    {δ F g : ℕ → ℝ → ℝ≥0} (hδ : IsDecreasingProfile n δ) (hf : ∀ q ∈ t, IsDecreasingProfile n (f q)) (hg : IsDecreasingProfile n g)
    (hF : ∀ i, ZeroEstimates.cut2 p (F i) = ∑ q ∈ t, w q • ZeroEstimates.cut2 p (f q i) + ZeroEstimates.cut2 p (g i)) :
    blockMinGram p n δ F = ∑ q ∈ t, (w q : ℝ) * blockMinGram p n δ (f q) + blockMinGram p n δ g := by
  have hi : ∀ i, logInner p (ZeroEstimates.cut2 p (δ i)) (ZeroEstimates.cut2 p (F i)) =
      ∑ q ∈ t, (w q : ℝ) * logInner p (ZeroEstimates.cut2 p (δ i)) (ZeroEstimates.cut2 p (f q i)) +
        logInner p (ZeroEstimates.cut2 p (δ i)) (ZeroEstimates.cut2 p (g i)) := by
    intro i
    rw [hF i, logInner_add_right (WindowConstruction2.admissible_sum t _ fun q hq => (Integrability.admissible_cut_out (hf q hq) i).smul (w q))
      (Integrability.admissible_cut_out hg i) (Integrability.admissible_cut_out hδ i),
      WindowConstruction2.logInner_weighted_sum t w _ (fun q hq => Integrability.admissible_cut_out (hf q hq) i)
        (Integrability.admissible_cut_out hδ i)]
  unfold blockMinGram
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem blockMinGram_upper_add_lower {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (H : WindowConstruction2.PiecewiseLinearInput N n a c U ω) {φ : ℕ → ℝ → ℝ≥0}
    (hφ : IsDecreasingProfile n φ) (hA : IsDecreasingProfile n (upperProjectiveProfile N a c)) (hC : IsDecreasingProfile n (lowerProjectiveProfile N a c)) :
    blockMinGram p n (upperProjectiveProfile N a c) φ + blockMinGram p n (lowerProjectiveProfile N a c) φ = ∑ w ∈ N, (blockMinGram p n (a w) φ + blockMinGram p n (c w) φ) := by
  have hi : ∀ i, logInner p (ZeroEstimates.cut2 p (φ i)) (ZeroEstimates.cut2 p (upperProjectiveProfile N a c i)) +
      logInner p (ZeroEstimates.cut2 p (φ i)) (ZeroEstimates.cut2 p (lowerProjectiveProfile N a c i)) =
        ∑ w ∈ N, (logInner p (ZeroEstimates.cut2 p (φ i)) (ZeroEstimates.cut2 p (a w i)) + logInner p (ZeroEstimates.cut2 p (φ i)) (ZeroEstimates.cut2 p (c w i))) := by
    intro i
    have e1 : ∑ w ∈ N, (ZeroEstimates.cut2 p (a w i) + ZeroEstimates.cut2 p (c w i)) =
        ∑ w ∈ N, (1 : ℝ≥0) • (ZeroEstimates.cut2 p (a w i) + ZeroEstimates.cut2 p (c w i)) := by simp
    rw [← logInner_add_right (Integrability.admissible_cut_out hA i) (Integrability.admissible_cut_out hC i) (Integrability.admissible_cut_out hφ i),
      WindowConstruction2.cut_out_profiles_sum_eq H i, e1,
      WindowConstruction2.logInner_weighted_sum N _ _ (fun w _ => (Integrability.admissible_cut_out (H.ha w) i).add
        (Integrability.admissible_cut_out (H.hc w) i)) (Integrability.admissible_cut_out hφ i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [NNReal.coe_one, one_mul, logInner_add_right (Integrability.admissible_cut_out (H.ha w) i) (Integrability.admissible_cut_out (H.hc w) i)
      (Integrability.admissible_cut_out hφ i)]
  have rhs : ∑ w ∈ N, (blockMinGram p n (a w) φ + blockMinGram p n (c w) φ) = ∑ w ∈ N, (blockMinGram p n φ (a w) + blockMinGram p n φ (c w)) :=
    Finset.sum_congr rfl fun w _ => by rw [blockMinGram_comm (a w), blockMinGram_comm (c w)]
  rw [rhs, blockMinGram_comm (upperProjectiveProfile N a c), blockMinGram_comm (lowerProjectiveProfile N a c)]
  unfold blockMinGram
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_add_distrib

theorem coneFamily_profile_assembly (hW : StandardWindowConventions) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsDecreasingProfile n (a v))
    (hc : ∀ v, IsDecreasingProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ admissibleWindow p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) {U : ι → Set ℝ} (hUMeasurable2 : ∀ i, MeasurableSet (U i))
    (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U)) (hUc : ⋃ i, U i = admissibleWindow p)
    (hconst : ∀ v ∈ N, ∀ m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a v m μ - c v m μ = ω * μ.toNNReal)
    {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep (pair2 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z (y v)) :
    ∃ (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0), (∀ m, n ≤ m → γ m = 0) ∧ IsDecreasingProfile n φ ∧
      (∀ m, ∀ μ ∈ admissibleWindow p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * weightedIndicatorSum2 U γ m μ = positiveWeightExcess N (a - c) m μ ∧
        tailProfile n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U γ m μ = lowerProjectiveProfile N a c m μ) ∧
      (coneFamily S n N U γ φ E₁ E₂ ⊞₂ hEval6 N y).HasFiniteDegree2 ∧
      (∀ s : OnePoint (ZMod p), (coneFamily S n N U γ φ E₁ E₂ ⊞₂ hEval6 N y).eval2 (embed2 (K := PrimeFieldClosure p) p s) =
        pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s ⊞₂ fibreInterp p N y s) ∧
      ∀ s : OnePoint (ZMod p), norm2 (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s ⊞₂ fibreInterp p N y s) ^ 2 ≤
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (averagedProjectiveFiltration S n N (U q.2) q.1 E₁ E₂)) +
          ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (hEval6 N y) := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0,
      ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal := by
    refine ⟨fun v m i => if h : v ∈ N then Classical.choose (hconst v h m i) else 0, ?_⟩
    intro v hWitness m i μ hμ
    simp only [hWitness, ↓reduceDIte]
    exact Classical.choose_spec (hconst v hWitness m i) μ hμ
  have H : WindowConstruction2.PiecewiseLinearInput N n a c U ω := ⟨hW, ha, hc, hac, hk, hPairwiseDisjoint2, hUc, hω⟩
  set γ := WindowConstruction2.normalizedExcessProfile N n ω with hGammaDef2
  set φ := WindowConstruction2.residualLowerProfile N n a c U γ with hPhiEq4
  have hγ : ∀ m, n ≤ m → γ m = 0 := by
    intro m hm
    funext i
    simp [hGammaDef2, WindowConstruction2.normalizedExcessProfile, not_lt.2 hm]
  have hφ : IsDecreasingProfile n φ := WindowConstruction2.residualLowerProfile_isDecreasing H hUMeasurable2
  have hUI : ∀ i, U i ⊆ admissibleWindow p := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hsfin, -, hAuxSpec, -⟩ := cone_family_properties S hW hk hE hUMeasurable2 hPairwiseDisjoint2 hUI γ hγ hφ
  have hA := isDecreasingProfile_upperMix (N := N) hW ha hc hac
  have hC := isDecreasingProfile_lowerMix (N := N) hW ha hc hac
  have hCA : ∀ i, ∀ μ ∈ admissibleWindow p, lowerProjectiveProfile N a c i μ ≤ upperProjectiveProfile N a c i μ := fun i μ hμ =>
    (lowerMix_upperMix_interlace (N := N) hW ha hc hac i μ hμ).1
  have hInvCardLeOne : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  have hCardGeThree : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hInvCardLeComplement : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
    rw [le_tsub_iff_right hInvCardLeOne, ← NNReal.coe_le_coe]
    push_cast
    have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hCardGeThree
    linarith
  have hFstLtN : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hoff : ∀ m μ, μ ∉ admissibleWindow p → weightedIndicatorSum2 U γ m μ = 0 := by
    intro m μ hμ
    unfold weightedIndicatorSum2
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun (Independence5.cutOut_rampIndicator (hUI i)) μ
    rw [← h]
    simp [ZeroEstimates.cut2, hμ]
  have hPhiZeroOutside : ∀ j μ, μ ∉ admissibleWindow p → φ j μ = 0 := by
    intro j μ hμ
    simp [hPhiEq4, WindowConstruction2.residualLowerProfile, lowerProjectiveProfile, ZeroEstimates.cut2, hμ]
  have hWeightedSumEq : (fun m μ => tailProfile n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U γ m μ) = lowerProjectiveProfile N a c := by
    funext m μ
    by_cases hμ : μ ∈ admissibleWindow p
    · exact WindowConstruction2.residual_add_eq_lowerProfile H hμ m
    · simp [tailProfile, hoff _ _ hμ, hPhiZeroOutside _ _ hμ, lowerProjectiveProfile, ZeroEstimates.cut2, hμ]
  have hComplementSumEq : (fun m μ => tailProfile n U γ φ m μ + weightedIndicatorSum2 U γ m μ - (N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U γ m μ) =
      upperProjectiveProfile N a c := by
    funext m μ
    by_cases hμ : μ ∈ admissibleWindow p
    · have hle : (N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U γ m μ ≤ tailProfile n U γ φ m μ + weightedIndicatorSum2 U γ m μ :=
        (mul_le_of_le_one_left (by positivity) hInvCardLeOne).trans le_add_self
      have e1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (WindowConstruction2.normalized_profile_mul_eq_excess H m hμ)
      have e2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (WindowConstruction2.residual_add_eq_lowerProfile H hμ m)
      simp only [NNReal.coe_mul, NNReal.coe_add, WindowConstruction2.coe_one_sub_two_inv_card N hk, NNReal.coe_inv,
        NNReal.coe_natCast] at e1 e2
      rw [WindowConstruction2.lower_eq_half_sum_sub_excess H m hμ] at e2
      apply NNReal.eq
      rw [NNReal.coe_sub hle, WindowConstruction2.upper_eq_half_sum_add_excess H m hμ]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
      linear_combination e2 + e1
    · simp [tailProfile, hoff _ _ hμ, hPhiZeroOutside _ _ hμ, upperProjectiveProfile, ZeroEstimates.cut2, hμ]
  have hT : ∀ s : OnePoint (ZMod p), (coneFamily S n N U γ φ E₁ E₂).eval2 (embed2 (K := PrimeFieldClosure p) p s) =
      pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s := by
    intro s
    rw [hAuxSpec s, hComplementSumEq, hWeightedSumEq]
  have hFibreInterpProperty : ∀ s, Invariant2 Z (fibreInterp p N y s) := fun s => by
    refine TensorConstruction.supportFiberLimit_fixedByStabilizer (fun v hWitness => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
    simpa only [ImportedGap.invFun_projective_embedding] using hy w hw
  have hPairProperty : ∀ {b e : ℕ → ℝ → ℝ≥0}, IsDecreasingProfile n b → IsDecreasingProfile n e → ∀ (t : OnePoint (ZMod p)) (x : W.M.F),
      Invariant2 Z x → pairing2 (pairedCone S n b e E₁ E₂ t) x = 0 := fun hb he t x hx =>
    gram_eq_zero_of_indep hDataZ (WindowConstruction2.profileCone_inFixedPolar S hb he hE t) (ConeLemmas.Invariant2.of_pairedCone S hb he hE t) hx
  have hGenericFiberGram : ∀ s : OnePoint (ZMod p), pairing2 ((coneFamily S n N U γ φ E₁ E₂).eval2 (embed2 (K := PrimeFieldClosure p) p s))
      ((hEval6 N y).eval2 (embed2 (K := PrimeFieldClosure p) p s)) ≤ pairing2 (coneFamily S n N U γ φ E₁ E₂) (hEval6 N y) := by
    intro s
    rw [hT s, filtration_generic_fiber_eq, hPairProperty hA hC s _ (hFibreInterpProperty s), inner_comm]
    have hpc : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        0 ≤ pairing2 (γ q.1 q.2 • averagedProjectiveFiltration S n N (U q.2) q.1 E₁ E₂) (hEval6 N y) := by
      intro q hq
      rw [inner_comm, inner_smul_right2, averagedProjectiveFiltration, inner_smul_right2]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      refine le_trans (le_of_eq ?_) (double_sum_gram_le_filtration N y _)
      refine (Finset.sum_eq_zero fun v hWitness => Finset.sum_eq_zero fun w _ => ?_).symm
      rw [inner_comm]
      exact hPairProperty (Independence5.isDecreasingProfile_truncatedRamp (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq))
        (Independence5.isDecreasingProfile_truncatedRamp (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq).le) w _ (hy v hWitness)
    have hcc : 0 ≤ pairing2 (hEval6 N y) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
      rw [inner_comm]
      refine le_trans (le_of_eq ?_) (sum_gram_le_constant_lift N y _)
      refine (Finset.sum_eq_zero fun w hw => ?_).symm
      rw [inner_comm]
      exact hPairProperty hφ hφ _ _ (hy w hw)
    have hProductIndex := WindowConstruction2.sum_gram_le_gram_boxSum2 (Finset.range n ×ˢ Finset.univ)
      (fun q : ℕ × ι => γ q.1 q.2 • averagedProjectiveFiltration S n N (U q.2) q.1 E₁ E₂) (hEval6 N y)
    unfold coneFamily
    refine le_trans (add_nonneg ?_ hcc) (inner_box_left_of_compatible _ _ _)
    rw [inner_comm]
    exact (Finset.sum_nonneg hpc).trans hProductIndex
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨WindowConstruction2.normalized_profile_mul_eq_excess H m hμ, WindowConstruction2.residual_add_eq_lowerProfile H hμ m⟩,
    hsfin.box (projective_filtration_supporting N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [ProjectiveFiltration.genericFiber_box_of_gram_le _ _ _ (hGenericFiberGram s), hT s, filtration_generic_fiber_eq]
  have hn : norm2 (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s ⊞₂ fibreInterp p N y s) ^ 2 =
      norm2 (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s) ^ 2 + norm2 (fibreInterp p N y s) ^ 2 :=
    WindowConstruction2.norm_copySum_sq_of_indep hDataZ (WindowConstruction2.profileCone_inFixedPolar S hA hC hE s)
      (ConeLemmas.Invariant2.of_pairedCone S hA hC hE s) (hFibreInterpProperty s)
  have hNormSqEq : norm2 (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s) ^ 2 =
      blockMinGram p n (upperProjectiveProfile N a c) (upperProjectiveProfile N a c) + blockMinGram p n (lowerProjectiveProfile N a c) (lowerProjectiveProfile N a c) := by
    rw [← inner_self]
    exact gram_projectiveForm_same S hA hA hC hC hCA hCA hE s
  have hLeftFamilyValid : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), IsDecreasingProfile n (complementaryLayerProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => Independence5.isDecreasingProfile_upperSplit (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq)
  have hRightFamilyValid : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), IsDecreasingProfile n (partialLayerProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => Independence5.isDecreasingProfile_lowerSplit (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq) hInvCardLeOne
  have hIndexPairs : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (blockMinGram p n (upperProjectiveProfile N a c) (complementaryLayerProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹) +
        blockMinGram p n (lowerProjectiveProfile N a c) (partialLayerProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹)) ≤
      (γ q.1 q.2 : ℝ) * ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (averagedProjectiveFiltration S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    by_cases h0 : γ q.1 q.2 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    rw [← gram_projectiveForm_same S hA (hLeftFamilyValid q hq) hC (hRightFamilyValid q hq) hCA (fun i μ _ => Independence5.lowerSplit_le_upperSplit hInvCardLeComplement i μ) hE s]
    refine gram_profileCone_le_filtrationScore S hW (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq) hk hE ha hc hac (fun v => ω v q.1 q.2)
      (fun v hWitness μ hμ => hω v hWitness q.1 q.2 μ hμ) ?_ hDataZ hy s
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans one_pos (WindowConstruction2.one_lt_of_mem_admissibleWindow hW (hUI q.2 hμ))
    rw [WindowConstruction2.excess_eq_unitExcess_mul N hω q.1 q.2 hμ0 hμ]
    have hg : WindowConstruction2.unitExcess N ω q.1 q.2 ≠ 0 := by
      intro hg0
      apply h0
      simp only [hGammaDef2, WindowConstruction2.normalizedExcessProfile, hg0, zero_div, ite_self]
    exact mul_pos (pos_iff_ne_zero.2 hg) (Real.toNNReal_pos.2 hμ0)
  have hsum := Finset.sum_le_sum hIndexPairs
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hBlockMinSumLeScore : ∑ w ∈ N, (blockMinGram p n (a w) φ + blockMinGram p n (c w) φ) ≤ ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
      (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [ProjectiveFiltration.filtrationScore_constantLift, Finset.sum_map]
    simp only [ImportedGap.invFun_projective_embedding]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [inner_comm, ← projectiveForm_diag_const S hφ hE w]
    refine le_trans (le_of_eq ?_) (inner_box_left_of_compatible _ _ _)
    rw [inner_comm (pairedCone S n φ φ E₁ E₂ w), gram_projectiveForm_same S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
      (fun _ _ _ => le_rfl) hE w, hPairProperty hφ hφ w _ (hy w hw), add_zero]
  have hFibreNormSqLeScore : norm2 (fibreInterp p N y s) ^ 2 ≤ ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (hEval6 N y) := by
    have h1 : norm2 (hEval6 N y) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, pairing2 (y w) (pairedCone S n (a v) (c v) E₁ E₂ v) ≤
        ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂
          pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
            (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (hEval6 N y) :=
      norm_sq_add_gram_le_score N y fun w => pairedCone S n (a w) (c w) E₁ E₂ w
    have h0 : ∑ v ∈ N, ∑ w ∈ N, pairing2 (y w) (pairedCone S n (a v) (c v) E₁ E₂ v) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
        rw [inner_comm]
        exact hPairProperty (ha v) (hc v) v _ (hy w hw)
    have hReindexedSumEq : (fun v => y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂
          pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
            (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) = (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) := funext fun v => box_comm _ _
    have hFibreNormEq : norm2 (fibreInterp p N y s) = norm2 (hEval6 N y) := by rw [← filtration_generic_fiber_eq N y s, ProjectiveFiltration.normFromZero_genericFiber]
    rw [hReindexedSumEq, h0, add_zero, ← hFibreNormEq] at h1
    exact h1
  have hGammaFamily2 := blockMinGram_linear_right (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => complementaryLayerProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hA hLeftFamilyValid hφ (fun i => WindowConstruction2.cut_out_upper_profile_decomp H i)
  have hGammaFamily := blockMinGram_linear_right (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => partialLayerProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hC hRightFamilyValid hφ (fun i => WindowConstruction2.cut_out_lower_profile_decomp H i)
  beta_reduce at hGammaFamily2 hGammaFamily
  have hACResult := blockMinGram_upper_add_lower H hφ hA hC
  rw [hn, hNormSqEq]
  linarith

end ZeroEstimates.Cone
