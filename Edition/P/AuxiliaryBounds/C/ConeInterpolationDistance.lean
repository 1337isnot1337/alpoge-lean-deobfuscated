/- Reading edition
Bounds distances between paired cones via subspace distances, computes norms of cones plus
fibre interpolants under independence, and combines these to bound the interpolated cone
error by an integrated square difference.
-/

module
public import P.AuxiliaryBounds.B.BlockMinGramLinearity
public import P.AuxiliaryBounds.M.MeasurablePiecewiseProfileRefinement
public import P.AuxiliaryBounds.F.FibreInterpolationNormBound
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
public import P.AuxiliaryBounds.C.ConeStabilizerFixedness
public import P.AuxiliaryBounds.P.PairedFamilyBoxOrderLemmas
public import P.AuxiliaryBounds.D.DyadicWindowApproximation
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

private theorem dist_pairedCone_le {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (ha' : IsDecreasingProfile n a') (hc' : IsDecreasingProfile n c') (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (pairedCone S n a c E₁ E₂ v) (pairedCone S n a' c' E₁ E₂ v) ≤ √(logDistanceSq2 p n a a') + √(logDistanceSq2 p n c c') := by
  have hl := (nondegenerate_shear (p := p) hE v).1
  have h1 := dist_sq_layered_digit_sum S ha ha' hl.of_pair_left
  have h2 := dist_sq_layered_digit_sum S hc hc' hl.snd
  unfold pairedCone component2
  refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

private theorem normSq_pairedCone_add_fibreInterp {A C : ℕ → ℝ → ℝ≥0} (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hCA : ∀ i, ∀ μ ∈ admissibleInterval p, C i μ ≤ A i μ) (hE : Uniform2 (pair2 E₁ E₂)) {Δ : Type} {Z : SampleDomain → Δ}
    (hDataZ : Indep (pair2 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z (y v))
    (s : OnePoint (ZMod p)) :
    norm2 (pairedCone S n A C E₁ E₂ s ⊞₂ fibreInterp p N y s) ^ 2 = blockMinGram p n A A + blockMinGram p n C C + norm2 (fibreInterp p N y s) ^ 2 := by
  have hfix : Invariant2 Z (fibreInterp p N y s) := by
    refine TensorConstruction.fixed_by_stabilizer_support_fiber_limit (fun v hvMemMap => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvMemMap
    simpa only [ImportedGap.invFun_projective_embedding] using hy w hw
  have hInFixedPolar : InFixedPolar (pairedCone S n A C E₁ E₂ s) := by
    unfold pairedCone component2
    exact CoordinateModels.ProjectiveAction.inFixedPolar_box (equivariant_polar_layered_digit_sum S hA) (equivariant_polar_layered_digit_sum S hC) (nondegenerate_shear (p := p) hE s).1
  have hPairRelation : Invariant2 (pair2 E₁ E₂) (pairedCone S n A C E₁ E₂ s) := by
    have hu := (nondegenerate_shear (p := p) hE s).1
    exact Threshold.fixed_box (Invariant2.mono (ProjectiveLayers.fixedByStabilizer_layeredDigitSum S hA (Uniform2.of_pair_left hu)) (PiecewiseExcess.projective_pair_determinedBy E₁ E₂ s).1)
      (Invariant2.mono (ProjectiveLayers.fixedByStabilizer_layeredDigitSum S hC (Uniform2.snd hu)) (PiecewiseExcess.projective_pair_determinedBy E₁ E₂ s).2)
  have h0 : pairing2 (pairedCone S n A C E₁ E₂ s) (fibreInterp p N y s) = 0 := gram_eq_zero_of_indep hDataZ hInFixedPolar hPairRelation hfix
  have hn : norm2 (pairedCone S n A C E₁ E₂ s) ^ 2 = blockMinGram p n A A + blockMinGram p n C C := by
    rw [← inner_self]
    exact gram_projectiveForm_same S hA hA hC hC hCA hCA hE s
  rw [MetricCone.normOf_box_sq, h0, hn]
  ring

private theorem subspaceDistSq_le_of_pointwise2 {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ admissibleInterval p, |(a m μ : ℝ) - a' m μ| ≤ δ) : logDistanceSq2 p n a a' ≤ n * δ ^ 2 * (logMeasure p).real (admissibleInterval p) := by
  have hfin : IsFiniteMeasure (logMeasure p) := CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure3
  have hWindowMeasurable : MeasurableSet (admissibleInterval p) := measurableSet_admissibleWindow
  have key : ∀ i, weightDistSq p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (a' i)) ≤ δ ^ 2 * (logMeasure p).real (admissibleInterval p) := by
    intro i
    unfold weightDistSq
    have hle : ∀ μ, (((ZeroEstimates.cut2 p (a i) μ : ℝ≥0) : ℝ) - (ZeroEstimates.cut2 p (a' i) μ : ℝ≥0)) ^ 2 ≤
        (admissibleInterval p).indicator (fun _ => δ ^ 2) μ := by
      intro μ
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
        have := h i μ hμ
        nlinarith [abs_le.1 this, sq_abs ((a i μ : ℝ) - a' i μ)]
      · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
    calc ∫ μ, (((ZeroEstimates.cut2 p (a i) μ : ℝ≥0) : ℝ) - (ZeroEstimates.cut2 p (a' i) μ : ℝ≥0)) ^ 2 ∂logMeasure p
        ≤ ∫ μ, (admissibleInterval p).indicator (fun _ => δ ^ 2) μ ∂logMeasure p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            ((integrable_const (δ ^ 2)).indicator hWindowMeasurable) (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (logMeasure p).real (admissibleInterval p) := by
          rw [integral_indicator_const _ hWindowMeasurable, smul_eq_mul, mul_comm]
  unfold logDistanceSq2
  calc ∑ i ∈ Finset.range n, weightDistSq p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (a' i))
      ≤ ∑ i ∈ Finset.range n, δ ^ 2 * (logMeasure p).real (admissibleInterval p) := Finset.sum_le_sum fun i _ => key i
    _ = n * δ ^ 2 * (logMeasure p).real (admissibleInterval p) := by simp [mul_assoc]

theorem dist_interp_cone_sq_le (hW : StandardWindowConventions) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsDecreasingProfile n (a v))
    (hc : ∀ v, IsDecreasingProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep (pair2 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s : OnePoint (ZMod p)) :
    dist (fibreInterp p N (fun v => pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s ⊞₂ fibreInterp p N y s) ^ 2 ≤ integratedSquareDifference p n N a c := by
  obtain ⟨K, hK⟩ := mix_lipschitz_stability (N := N) hW ha hc hac
  set L : ℝ := (logMeasure p).real (admissibleInterval p) with hL
  set D : ℝ := dist (fibreInterp p N (fun v => pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s ⊞₂ fibreInterp p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + √(integratedSquareDifference p n N a c + K * δ) + 2 * √(K * δ) ∧
        0 ≤ integratedSquareDifference p n N a c + K * δ := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', hMeasSet, hUAux, hUc, -, hst, hint, hApproxDist, -, hconst, -⟩ :=
      exists_piecewise_linear_profile_refinement (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    have ha' : ∀ v, IsDecreasingProfile n (a' v) := fun v => (hst v).1
    have hc' : ∀ v, IsDecreasingProfile n (c' v) := fun v => (hst v).2
    obtain ⟨γ, φ, hγ, hφ, -, hfin, hPhiAux, hnorm⟩ :=
      coneFamily_profile_assembly S hW ha' hc' hint hk hE hMeasSet hUAux hUc (fun v _ m i => hconst v m i) hDataZ hy
    have hUI : ∀ i, U i ⊆ admissibleInterval p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, hSumAux⟩ := cone_family_properties S hW hk hE hMeasSet hUAux hUI γ hγ hφ
    have hMappedFamily := hSumAux (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
    have hMappedFiltration := ProjectiveFiltration.finiteDegree_box_and_score_le (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
      hsfin (projective_filtration_supporting N y).fin
    have hn := hnorm s
    have H' : ProjectiveFiltration.IsSupportingFiltration (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
        (hEval6 N fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) := projective_filtration_supporting N (fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v)
    have hFiltrationAtPoint := H'.twice_score_sub_norm_sq_le hfin
    rw [← ProjectiveFiltration.normFromZero_genericFiber (s := (embed2 (K := PrimeFieldClosure p) p) s), hPhiAux s] at hFiltrationAtPoint
    have hfd := ProjectiveFiltration.dist_genericFiber_le (coneFamily S n N U γ φ E₁ E₂ ⊞₂ hEval6 N y)
      (hEval6 N fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (embed2 (K := PrimeFieldClosure p) p) s)
    rw [hPhiAux s, filtration_generic_fiber_eq] at hfd
    have hSumEq : norm2 (hEval6 N fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) =
        norm2 (fibreInterp p N (fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := by
      rw [← filtration_generic_fiber_eq, ProjectiveFiltration.normFromZero_genericFiber]
    rw [hSumEq] at hFiltrationAtPoint
    have hPointEstimate := norm_fibreInterp_shiftedStep_sq_le S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE hDataZ hy s
    rw [← mix_energy_identity hW ha' hc' hint] at hPointEstimate
    have hA' := isDecreasingProfile_upperMix (N := N) hW ha' hc' hint
    have hC' := isDecreasingProfile_lowerMix (N := N) hW ha' hc' hint
    have hT' := normSq_pairedCone_add_fibreInterp S hA' hC' (fun i μ hμ => (lowerMix_upperMix_interlace (N := N) hW ha' hc' hint i μ hμ).1) hE hDataZ hy s
    have hPointDist : dist (fibreInterp p N (fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (pairedCone S n (upperProjectiveProfile N a' c') (lowerProjectiveProfile N a' c') E₁ E₂ s ⊞₂ fibreInterp p N y s) ^ 2 ≤ integratedSquareDifference p n N a' c' := by
      rw [dist_comm]
      have h0 : 0 ≤ dist (pairedCone S n (upperProjectiveProfile N a' c') (lowerProjectiveProfile N a' c') E₁ E₂ s ⊞₂ fibreInterp p N y s)
          (fibreInterp p N (fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := dist_nonneg
      nlinarith [hfd, hFiltrationAtPoint, hPointEstimate, hT', hMappedFamily, hMappedFiltration, hn]
    obtain ⟨approximation, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint hApproxDist
    have hErrorSumNonneg : 0 ≤ integratedSquareDifference p n N a c + K * δ := by
      have := abs_le.1 approximation
      nlinarith [sq_nonneg (dist (fibreInterp p N (fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (pairedCone S n (upperProjectiveProfile N a' c') (lowerProjectiveProfile N a' c') E₁ E₂ s ⊞₂ fibreInterp p N y s))]
    refine ⟨?_, hErrorSumNonneg⟩
    have d1 : dist (fibreInterp p N (fun v => pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (fibreInterp p N (fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
      have h1 := ProjectiveFiltration.dist_genericFiber_le (hEval6 N fun v => pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (hEval6 N fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (embed2 (K := PrimeFieldClosure p) p) s)
      rw [filtration_generic_fiber_eq, filtration_generic_fiber_eq] at h1
      have h2 := (projective_filtration_supporting N fun v => pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v).dist_le2 H'
      rw [Finset.sum_map] at h2
      simp only [ImportedGap.invFun_projective_embedding] at h2
      refine h1.trans (h2.trans ?_)
      have hSumConst : ∑ _v ∈ N, 2 * √(n * δ ^ 2 * L) = (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hSumConst]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (dist_pairedCone_le S (ha v) (hc v) (ha' v) (hc' v) hE v).trans ?_
      rw [two_mul]
      exact add_le_add
        (Real.sqrt_le_sqrt (subspaceDistSq_le_of_pointwise2 fun m μ hμ => (hApproxDist v m μ hμ).1))
        (Real.sqrt_le_sqrt (subspaceDistSq_le_of_pointwise2 fun m μ hμ => (hApproxDist v m μ hμ).2))
    have d2 : dist (fibreInterp p N (fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (pairedCone S n (upperProjectiveProfile N a' c') (lowerProjectiveProfile N a' c') E₁ E₂ s ⊞₂ fibreInterp p N y s) ≤
          √(integratedSquareDifference p n N a c + K * δ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (hPointDist.trans (by linarith [(abs_le.1 approximation).2]))
    have d3 : dist (pairedCone S n (upperProjectiveProfile N a' c') (lowerProjectiveProfile N a' c') E₁ E₂ s ⊞₂ fibreInterp p N y s)
        (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s ⊞₂ fibreInterp p N y s) ≤ 2 * √(K * δ) := by
      refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (dist_pairedCone_le S hA' hC' (isDecreasingProfile_upperMix hW ha hc hac) (isDecreasingProfile_lowerMix hW ha hc hac) hE s).trans ?_
      exact add_le_add (Real.sqrt_le_sqrt hKA) (Real.sqrt_le_sqrt hKC)
    have := dist_triangle4 (fibreInterp p N (fun v => pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
      (fibreInterp p N (fun v => pairedCone S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (pairedCone S n (upperProjectiveProfile N a' c') (lowerProjectiveProfile N a' c') E₁ E₂ s ⊞₂ fibreInterp p N y s)
      (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s ⊞₂ fibreInterp p N y s)
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := dist_nonneg
  set F : ℝ → ℝ := fun δ => (max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0) ^ 2 - K * δ
    with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF0 : F 0 = D ^ 2 := by
    simp [hF, hD0]
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (D ^ 2)) := by
    rw [← hF0]
    exact hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hEventuallyFLe : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), F δ ≤ integratedSquareDifference p n N a c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨h1, h2⟩ := key δ hδ.1 hδ.2.le
    simp only [hF]
    rcases le_total (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have hs := Real.sq_sqrt h2
      have hs0 := Real.sqrt_nonneg (integratedSquareDifference p n N a c + K * δ)
      nlinarith
  exact le_of_tendsto hlim hEventuallyFLe

end ZeroEstimates.Cone
