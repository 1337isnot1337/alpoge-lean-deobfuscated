/- Reading edition
Defines an integrated difference of squared profile quantities and proves symmetry,
additivity, and a parallelogram identity for the associated pairings.
-/

module
public import P.AuxiliaryBounds.C.CombinedTestFamilyEstimates
public import P.AuxiliaryBounds.F.FibreInterpolationNormBound
public import P.AuxiliaryBounds.P.ProfileStepInterlacingAndExcess
public import P.AuxiliaryBounds.L.LayerProfileNormComputations
public import P.AuxiliaryBounds.C.CutOutLogInnerProductRules
public import P.AuxiliaryBounds.S.ShearPairShiftedSteps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)

def profileEnergyDifference (N : Finset (OnePoint (ZMod p))) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p,
    (1 / 2 : ℝ) * (((scaledNormalizedWeight N (fun _ i ν => t.toNNReal * (rStep t lam e om n i ν - sStep t lam e om n i ν)) m μ : ℝ)) ^ 2 -
      ((positiveWeightExcess N (fun _ i ν => t.toNNReal * (rStep t lam e om n i ν - sStep t lam e om n i ν)) m μ : ℝ)) ^ 2) ∂logMeasure p

theorem canonical_pair_satisfies_relation {n : ℕ} (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (w : OnePoint (ZMod p)) :
    IsAdaptedProjectiveBasis E₁ E₂ w (projectiveForm E₁ E₂ w) (projectiveCompanion E₁ E₂ w) := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [projectiveForm, ratio_scalar_descends, Fin.sum_univ_two]
    · funext ω
      simp [projectiveCompanion, ratio_scalar_descends, Fin.sum_univ_two]
  | coe s =>
    refine ⟨!![1, (s.val : ZMod (p ^ n)); 0, 1], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [projectiveForm, ratio_scalar_descends, Fin.sum_univ_two]
    · funext ω
      simp [projectiveCompanion, ratio_scalar_descends, Fin.sum_univ_two]

theorem is_decreasing_profile_smul3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0) : IsDecreasingProfile n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem block_min_gram_comm (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : blockMinGram p n a b = blockMinGram p n b a := by
  unfold blockMinGram
  exact Finset.sum_congr rfl fun i _ => CutOutLogInner.gram_le_gram_reduce2 fun μ _ => mul_comm _ _

theorem block_min_gram_add_left {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hc : IsDecreasingProfile n c) :
    blockMinGram p n (fun i μ => a i μ + b i μ) c = blockMinGram p n a c + blockMinGram p n b c := by
  unfold blockMinGram
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨boundA2, hBoundA⟩ := ha.2.1
  obtain ⟨boundB, hBoundB⟩ := hb.2.1
  obtain ⟨boundC, hBc⟩ := hc.2.1
  exact CutOutLogInner.logInner_cutOut_add_left (ha.1 i) ⟨boundA2, fun μ => hBoundA i μ⟩ (hb.1 i) ⟨boundB, fun μ => hBoundB i μ⟩ (hc.1 i)
    ⟨boundC, fun μ => hBc i μ⟩

theorem log_inner_cut_out_parallelogram {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hg : Measurable g)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hgf : ∀ μ ∈ admissibleInterval p, g μ ≤ f μ) :
    weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p f) + weightInner p (ZeroEstimates.cut2 p g) (ZeroEstimates.cut2 p g) =
      weightInner p (ZeroEstimates.cut2 p (f + g)) (ZeroEstimates.cut2 p (f + g)) / 2 + weightInner p (ZeroEstimates.cut2 p (f - g)) (ZeroEstimates.cut2 p (f - g)) / 2 := by
  obtain ⟨hfBound, hBf⟩ := hfb
  obtain ⟨boundG, hBg⟩ := hgb
  have hConeAdd :=
    ZeroEstimates.Cone.is_window_weight_cut_out (p := p) (hf.add hg) ⟨hfBound + boundG, fun μ => add_le_add (hBf μ) (hBg μ)⟩
  have pd := ZeroEstimates.Cone.is_window_weight_cut_out (p := p) (hf.sub hg) ⟨hfBound, fun μ => tsub_le_self.trans (hBf μ)⟩
  have pf := ZeroEstimates.Cone.is_window_weight_cut_out (p := p) hf ⟨hfBound, hBf⟩
  have hConeG := ZeroEstimates.Cone.is_window_weight_cut_out (p := p) hg ⟨boundG, hBg⟩
  unfold weightInner
  rw [← integral_add (ZeroEstimates.Cone.isDecreasingProfile_smul2 pf.1 pf.1) (ZeroEstimates.Cone.isDecreasingProfile_smul2 hConeG.1 hConeG.1), ← integral_div, ← integral_div,
    ← integral_add ((ZeroEstimates.Cone.isDecreasingProfile_smul2 hConeAdd.1 hConeAdd.1).div_const 2) ((ZeroEstimates.Cone.isDecreasingProfile_smul2 pd.1 pd.1).div_const 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ZeroEstimates.cut2]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [Set.indicator_of_mem hμ, Pi.add_apply, Pi.sub_apply, NNReal.coe_add, NNReal.coe_sub (hgf μ hμ)]
    ring
  · simp [Set.indicator_of_notMem hμ]

theorem sum_projective_local_pairing_bound (hW : StandardWindowConventions) {t lam e auxParameter : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : ProfileHypotheses t lam e auxParameter k i₀ n om)
    {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hCoordPairNondeg2 : Uniform2 (pair2 firstCoord secondCoord)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : CombinedTestEstimate system n firstCoord secondCoord t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ N) {M : ℝ} (hM : 1 ≤ M)
    (hGramSumLe2 : blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (w : FrobeniusProjectiveFiltration p W.M) (hw : w.HasFiniteDegree2) :
    ∑ v ∈ N, (ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v)
        (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord v) w - t * pairing2 T.β.η w) - w.degree4 ≤
      norm2 w ^ 2 / 2 + (1 / 2) * (lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) +
        blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om)) + profileEnergyDifference N t lam e om n + 10 * lam ^ 2 * M * ε₁) := by
  classical
  have ht := h.t_pos
  have hLamNonneg : 0 ≤ lam := by rw [h.hLamEq7]; positivity
  have hCoeLamToNNReal : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ hLamNonneg
  have hLamToNNRealEq : lam.toNNReal = (k : ℝ≥0) * t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, hCoeLamToNNReal, Real.coe_toNNReal _ ht.le, h.hLamEq7]
    simp
  obtain ⟨hpS, hQ2, hPSAux, hQAux⟩ := first_profiles_decreasing h
  have hBetaAux : IsDecreasingProfile n (boundedXProfile t lam e om) := (aux_profiles_decreasing h).1
  have hOmegaAux : IsDecreasingProfile n (sideLengthProfile e om) := (aux_profiles_decreasing h).2
  have hpos : ∀ μ ∈ admissibleInterval p, 0 < μ := fun μ hμ => one_pos.trans (mem_window_bounds hW hμ).1
  have hint : ∀ i, ∀ μ ∈ admissibleInterval p, sStep t lam e om n i μ ≤ rStep t lam e om n i μ ∧
      rStep t lam e om n (i + 1) μ ≤ sStep t lam e om n i μ := fun i μ hμ => (profile_monotone_bounds h i (hpos μ hμ)).2.1
  have hinv : ∀ v, Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 (K := PrimeFieldClosure p) p v) = v :=
    fun v => Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective v
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord v with hz
  have H := projective_filtration_supporting N z
  have hGramSumEq : ∑ v ∈ N, (ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v) w - t * pairing2 T.β.η w) - w.degree4 =
      ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) w -
        lam * pairing2 w T.β.η := by
    rw [ProjectiveFiltration.filtrationScore, Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, inner_comm T.β.η w]
    simp only [hinv]
    linear_combination (pairing2 w T.β.η) * h.hLamEq7
  rw [hGramSumEq]
  have h1 := H.le w hw
  have h2 := inner_sub_le_norm_mul_dist w (hEval6 N z) (lam.toNNReal • T.β.η)
  rw [MetricCone.inner_smul_right2, hCoeLamToNNReal] at h2
  have hd := dist_sq_eq_norm_sq_sub_inner (hEval6 N z) (lam.toNNReal • T.β.η)
  rw [normOf_smul, MetricCone.inner_smul_right2, hCoeLamToNNReal] at hd
  have hframe : ∀ u, IsAdaptedProjectiveBasis firstCoord secondCoord u (projectiveForm firstCoord secondCoord u) (projectiveCompanion firstCoord secondCoord u) := canonical_pair_satisfies_relation firstCoord secondCoord
  have hzf : (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) = fun v => t.toNNReal •
      (layeredDigitSum system n (rStep t lam e om n) (projectiveForm firstCoord secondCoord (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) ⊞₂
        layeredDigitSum system n (sStep t lam e om n) (projectiveCompanion firstCoord secondCoord (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) := by
    funext v
    simp only [hz]
    rw [projective_eq_digit_sums_of_frame system hPSAux hQAux hint hCoordPairNondeg2 (hframe _)]
  have hnew := T.disjoint_extension N hNN hN (projectiveForm firstCoord secondCoord) (projectiveCompanion firstCoord secondCoord)
    (fun v _ => hframe v)
  have hLeEta := H.le T.β.η T.β.hasFiniteDegree
  rw [hzf] at hLeEta
  rw [inner_comm T.β.η] at hLeEta

  have ha : ∀ _v : OnePoint (ZMod p), IsDecreasingProfile n (t.toNNReal • rStep t lam e om n) :=
    fun _ => is_decreasing_profile_smul3 hPSAux _
  have hc : ∀ _v : OnePoint (ZMod p), IsDecreasingProfile n (t.toNNReal • sStep t lam e om n) :=
    fun _ => is_decreasing_profile_smul3 hQAux _
  have hac : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ admissibleInterval p,
      (t.toNNReal • sStep t lam e om n) i μ ≤ (t.toNNReal • rStep t lam e om n) i μ ∧
        (t.toNNReal • rStep t lam e om n) (i + 1) μ ≤ (t.toNNReal • sStep t lam e om n) i μ := by
    intro _ i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint i μ hμ).1 (by positivity),
      mul_le_mul_of_nonneg_left (hint i μ hμ).2 (by positivity)⟩
  have hConstFamily := norm_fibreInterp_shiftedStep_sq_le system (N := N) (a := fun _ => t.toNNReal • rStep t lam e om n)
    (c := fun _ => t.toNNReal • sStep t lam e om n) ha hc (fun v i μ hμ => (hac v i μ hμ).1) hCoordPairNondeg2
    (Z := fun _ : SampleDomain => ()) (FiniteProbability.indep_const_unit hCoordPairNondeg2.1) (y := fun _ => 0) (fun _ _ => fun g _ => action_zero g)
    OnePoint.infty
  have hConstFamilyEq : (fun v => pairedCone system n ((fun _ => t.toNNReal • rStep t lam e om n) v)
      ((fun _ => t.toNNReal • sStep t lam e om n) v) firstCoord secondCoord v ⊞₂ (fun _ => (0 : W.M.F)) v) = z := by
    funext v
    simp only [box_zero, hz]
    exact ZeroEstimates.Cone.SaturatedFiltration.shearPair_smul system hPSAux hQAux _ hCoordPairNondeg2 v
  rw [hConstFamilyEq, ← filtration_generic_fiber_eq N z, ProjectiveFiltration.normFromZero_genericFiber, ImportedGap.forty_sigma_le_two_hundred_sq, normOf_zero,
    ← mix_energy_identity hW ha hc hac] at hConstFamily

  have hdiff : ((fun _ => t.toNNReal • rStep t lam e om n) - fun _ => t.toNNReal • sStep t lam e om n) =
      fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * rStep t lam e om n i ν - t.toNNReal * sStep t lam e om n i ν := by
    funext v i ν
    rfl
  have hScaledPairEq : integratedSquareDifference p n N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n) =
      profileEnergyDifference N t lam e om n := by
    have hd' : ((fun _ => t.toNNReal • rStep t lam e om n) - fun _ => t.toNNReal • sStep t lam e om n) =
        fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * (rStep t lam e om n i ν - sStep t lam e om n i ν) := by
      rw [hdiff]
      funext v i ν
      rw [mul_tsub]
    unfold integratedSquareDifference profileEnergyDifference
    rw [hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]

  have hA := isDecreasingProfile_upperMix (N := N) hW ha hc hac
  have hC := isDecreasingProfile_lowerMix (N := N) hW ha hc hac
  have hCA := lowerMix_upperMix_interlace (N := N) hW ha hc hac
  have hsum := upperMix_add_lowerMix (N := N) ha hc hac
  have hsub := upperMix_sub_lowerMix (N := N) ha hc hac
  have hScaledBlockMinGram : blockMinGram p n (upperProjectiveProfile N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n)) (upperProjectiveProfile N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n)) + blockMinGram p n (lowerProjectiveProfile N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n)) (lowerProjectiveProfile N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n)) =
      lam ^ 2 * (blockMinGram p n (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ)
          (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) +
        blockMinGram p n (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ)) := by
    rw [← mul_integral_logMeasure hW h]
    simp only [blockMinGram]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨boundA, hBA⟩ := hA.2.1
    obtain ⟨boundC2, hBC⟩ := hC.2.1
    rw [log_inner_cut_out_parallelogram (hA.1 m) ⟨boundA, fun μ => hBA m μ⟩ (hC.1 m) ⟨boundC2, fun μ => hBC m μ⟩
      fun μ hμ => (hCA m μ hμ).1]
    congr 1
    · congr 1
      refine CutOutLogInner.gram_le_gram_reduce2 fun μ hμ => ?_
      have e1 : (upperProjectiveProfile N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n) m + lowerProjectiveProfile N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n) m) μ = lam.toNNReal * (rStep t lam e om n m μ + sStep t lam e om n m μ) := by
        rw [Pi.add_apply, hsum m μ hμ]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, hN, nsmul_eq_mul, hLamToNNRealEq]
        ring
      rw [e1]
    · congr 1
      refine CutOutLogInner.gram_le_gram_reduce2 fun μ hμ => ?_
      have e2 : (upperProjectiveProfile N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n) m - lowerProjectiveProfile N (fun _ => t.toNNReal • rStep t lam e om n) (fun _ => t.toNNReal • sStep t lam e om n) m) μ = lamScaledTauSum t lam e om n m μ := by
        rw [Pi.sub_apply, hsub m μ hμ, hdiff]
        exact constant_step_excess_eq_stage_value hW h N hN m (Finset.mem_range.1 hm) hμ
      rw [e2]
  rw [hScaledBlockMinGram, hScaledPairEq] at hConstFamily

  have hQ := ZeroEstimates.Cone.SaturatedFiltration.normSq_shiftedStep_eq system hpS hQ2 hCoordPairNondeg2 OnePoint.infty
  have hEtaNormLe : norm2 T.β.η ≤ ε₁ + norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord OnePoint.infty) := by
    rw [← ProjectiveFiltration.normFromZero_genericFiber T.β.η (embed2 (K := PrimeFieldClosure p) p OnePoint.infty)]
    have h3 := dist_triangle (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p OnePoint.infty))
      (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord OnePoint.infty) 0
    have h4 := T.β.dist_le4 OnePoint.infty
    show dist _ 0 ≤ ε₁ + dist _ 0
    linarith
  have hx0 := normOf_nonneg (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord OnePoint.infty)
  have hy0 := normOf_nonneg T.β.η
  have hInfinityNormLeM : norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord OnePoint.infty) ≤ M := by
    nlinarith
  have hy2 : norm2 T.β.η ^ 2 ≤ (ε₁ + norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord OnePoint.infty)) ^ 2 :=
    pow_le_pow_left₀ hy0 hEtaNormLe 2
  have hEtaNormSqLe : norm2 T.β.η ^ 2 ≤ blockMinGram p n (pS t lam e om n) (pS t lam e om n) +
      blockMinGram p n (qStep t lam e om n) (qStep t lam e om n) + 3 * M * ε₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hInfinityNormLeM hε₀, mul_le_mul_of_nonneg_left hε₁ hε₀]
  have hpb := ZeroEstimates.Cone.SaturatedFiltration.isDecreasingProfile_add hpS hBetaAux
  have hqb := ZeroEstimates.Cone.SaturatedFiltration.isDecreasingProfile_add hQ2 hOmegaAux
  have g1 : blockMinGram p n (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) = blockMinGram p n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) +
      blockMinGram p n (boundedXProfile t lam e om) (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) :=
    block_min_gram_add_left (p := p) hpS hBetaAux hpb
  have g2 := block_min_gram_add_left (p := p) hpS hBetaAux hpS
  have hGramPSBetaBeta := block_min_gram_add_left (p := p) hpS hBetaAux hBetaAux
  have hBlockMinGramAddEq : blockMinGram p n (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) = blockMinGram p n (qStep t lam e om n) (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) +
      blockMinGram p n (sideLengthProfile e om) (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) :=
    block_min_gram_add_left (p := p) hQ2 hOmegaAux hqb
  have hGramQOmegaQ := block_min_gram_add_left (p := p) hQ2 hOmegaAux hQ2
  have hGramQOmegaOmega := block_min_gram_add_left (p := p) hQ2 hOmegaAux hOmegaAux
  have s1 := block_min_gram_comm (p := p) n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ)
  have s2 := block_min_gram_comm (p := p) n (boundedXProfile t lam e om) (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ)
  have hGramPSBeta := block_min_gram_comm (p := p) n (pS t lam e om n) (boundedXProfile t lam e om)
  have hGramQSum := block_min_gram_comm (p := p) n (qStep t lam e om n) (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ)
  have hGramOmegaSum := block_min_gram_comm (p := p) n (sideLengthProfile e om) (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ)
  have hGramQOmega := block_min_gram_comm (p := p) n (qStep t lam e om n) (sideLengthProfile e om)
  have hip := hnew.trans hLeEta
  have hLamSqNonneg : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hLamSqMulLe := mul_le_mul_of_nonneg_left hEtaNormSqLe hLamSqNonneg
  have hTwoLamMulLe := mul_le_mul_of_nonneg_left hip (by positivity : (0 : ℝ) ≤ 2 * lam)
  have hLamSqEpsLe : lam ^ 2 * ε₁ ≤ lam ^ 2 * (M * ε₁) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ hM) hLamSqNonneg
  have hLamSqMEpsNonneg : 0 ≤ lam ^ 2 * M * ε₁ := mul_nonneg (mul_nonneg hLamSqNonneg (by linarith)) hε₀
  have key : blockMinGram p n (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) +
      blockMinGram p n (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) - 2 * (blockMinGram p n (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) (pS t lam e om n) + blockMinGram p n (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) (qStep t lam e om n)) + (blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n)) = (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om)) := by
    linarith
  have hScaledEtaDistSqLe : dist (hEval6 N z) (lam.toNNReal • T.β.η) ^ 2 ≤ lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) +
      blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om)) + profileEnergyDifference N t lam e om n + 10 * lam ^ 2 * M * ε₁ := by
    rw [hd]
    linear_combination hConstFamily + hLamSqMulLe + hTwoLamMulLe + 2 * hLamSqEpsLe + 5 * hLamSqMEpsNonneg + lam ^ 2 * key
  linear_combination h1 + h2 + (1 / 2 : ℝ) * sq_nonneg (norm2 w - dist (hEval6 N z) (lam.toNNReal • T.β.η)) +
    (1 / 2 : ℝ) * hScaledEtaDistSqLe

end ZeroEstimates
