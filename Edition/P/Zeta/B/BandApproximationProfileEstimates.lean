/- Reading edition
Combines band approximation with profile bounds to establish weight stability, Gram upper
bounds and a Busemann estimate for sums over fibers.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.C.CoverWeightsAndGramErrorBounds
public import P.Zeta.S.SliceSumApproximation
public import P.Zeta.T.TopModulusToProfileStability
public import P.Zeta.C.ChainEndpointProfileStability
public import P.Zeta.S.StabilityOfDominatedProfiles
public import P.Zeta.H.HeightApproximationModulusSelection
public import P.Zeta.A.ApproximantComparisonAcrossPrimes
public import P.Zeta.T.TopModulusLiftAndLinearAction
public import P.Zeta.O.OrthogonalProfileSuperadditivity
public import P.Zeta.D.DisjointSliceWeightOrthogonality
public import P.Zeta.G.GatheredProfileGeometry
public import P.ZeroEstimates.R.RenamedLevelPlaceEstimates
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Zeta.C.ChangeOfVariablesGramBound
public import P.Zeta.G.GatheredRowAndSumNormBounds
public import P.Zeta.T.TopModulusProfileSizeBounds
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.ZeroEstimates.E.EntropyAndCenteredConeSumBounds
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field CoverEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weight_stability_of_level_bound (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r₀ : ℕ) (v : WeightProfile L) (f : DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, f τ j ≤ m) → GaloisWeightFamily.On2 E.g m (E.weight3 v) → (∀ τ j μ, E.weight3 v τ j μ ≤ E.weightLevelSet f τ j μ) →
      (∀ V, E.classMass f V ≤ r₀) → E.liftStable m r₀ (E.Z ^ k)⁻¹ (E.weight3 v) := by
  intro k
  obtain ⟨k₁, c₁, hA⟩ := profile_stability_of_top_stability (L := L) k
  obtain ⟨c₂, hS⟩ := SliceDecomposition.dist_gathered_sum_over_slices_le hH (k₁ + 3)
  obtain ⟨k₄, c₄, hL⟩ := profile_stability_of_le (L := L) (k₁ + 3)
  obtain ⟨cAdmissible, hC⟩ := level_stability_of_chain_endpoint hH k₄
  obtain ⟨c₆, hAdmissible37⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  refine ⟨c₁ + c₂ + c₄ + cAdmissible + c₆, fun E hE m r₀ v f hm1 hMLeZ3 hmn hr hf hWitness hvf htSpec => ?_⟩
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hCubeBound : E.Z ^ 3 / 4 ≤ E.Z ^ 3 := by have := pow_pos hZPos 3; linarith
  have hAllV : ∀ V, E.liftStable m r₀ (E.Z ^ (k₁ + 3))⁻¹ (E.weight3 (E.restrictToClass v V)) := by
    intro V
    have hSingleLeM2 : ∀ τ j, SliceDecomposition.sliceScheme E f V τ j ≤ m := fun τ j => (restricted_scheme_le E f {V} τ j).trans (hf τ j)
    have hc0 : ∀ τ j, E.index7 ≤ j → SliceDecomposition.sliceScheme E f V τ j = 0 := fun τ j hj => restricted_scheme_eq_zero_of_le E f {V} τ hj
    have hLayoutSizeLe : (E.total_layout_size_le (SliceDecomposition.sliceScheme E f V) : ℝ) ≤ E.Z ^ 3 :=
      (SliceDecomposition.total_size_le_cube_div_four E hMLeZ3 hSingleLeM2).trans hCubeBound
    have hch := hC E (hE.mono (by omega)) m _ _ hm1 hMLeZ3 hmn hLayoutSizeLe (SliceDecomposition.scheme_bounded_support_valid E hSingleLeM2 hc0)
    have hr' : E.liftStable m r₀ (E.Z ^ k₄)⁻¹ (E.weightLevelSet (SliceDecomposition.sliceScheme E f V)) :=
      hch.mono le_rfl (by rw [SliceDecomposition.total_size_slice_scheme]; exact htSpec V) le_rfl
    have hon : GaloisWeightFamily.On2 E.g m (E.weight3 (E.restrictToClass v V)) := by
      rw [← SliceDecomposition.restrict_weights_singleton]
      exact SliceDecomposition.profile_on_weight_restrict E hWitness _
    have hle : ∀ τ j μ, E.weight3 (E.restrictToClass v V) τ j μ ≤ E.weightLevelSet (SliceDecomposition.sliceScheme E f V) τ j μ := by
      intro τ j μ
      rw [← SliceDecomposition.restrict_weights_singleton]
      exact SliceDecomposition.weight_restrict_le_level_set E hvf _ τ j μ
    exact hL E (hE.mono (by omega)) m r₀ _ _ hm1 hMLeZ3 hmn hon (SliceDecomposition.hMapLevels E hSingleLeM2) hr hle hr'
  refine hA E (hE.mono (by omega)) m r₀ (E.weight3 v) hm1 hMLeZ3 hmn hWitness hr ?_
  intro indexType X H hNondegXH
  obtain ⟨hX, -, -⟩ := nondegenerate_pair_iff.1 (show Uniform2 (pair2 X H) from hNondegXH)
  have hX' := SliceDecomposition.nondegenerate_replace_high_digits E hr X H hNondegXH
  have htf : (E.total_layout_size_le f : ℝ) ≤ E.Z ^ 3 := (SliceDecomposition.total_size_le_cube_div_four E hMLeZ3 hf).trans hCubeBound
  have hSt := SliceDecomposition.admissible_top_of_admissible E htf indexType.1
  have hTopEstimate := hAdmissible37 E (hE.mono (by omega)) m (E.total_layout_size_le f) E.top hm1 hMLeZ3 hmn htf hSt
  have h1 := hS E (hE.mono (by omega)) m E.top v f X hm1 hMLeZ3 hmn hf hWitness hvf hTopEstimate hSt hX
  have h2 := hS E (hE.mono (by omega)) m E.top v f (E.liftWithHigh r₀ X H) hm1 hMLeZ3 hmn hf hWitness hvf hTopEstimate hSt hX'
  have hres := SliceDecomposition.reduce_replace_high_digits E hr X H
  have h3 : dist (coneSum E.siteImage fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) E.top X)
      (coneSum E.siteImage fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) E.top (E.liftWithHigh r₀ X H)) ≤
        E.siteImage.card * (E.Z ^ (k₁ + 3))⁻¹ := by
    refine (ZetaTheory.ApproximantComparison.dist_finset_box_sum_le4 _ _ _).trans ?_
    calc ∑ V ∈ E.siteImage, dist (E.restrictedGather (E.weight3 (E.restrictToClass v V)) E.top X)
          (E.restrictedGather (E.weight3 (E.restrictToClass v V)) E.top (E.liftWithHigh r₀ X H))
        ≤ ∑ _V ∈ E.siteImage, (E.Z ^ (k₁ + 3))⁻¹ := by
          refine Finset.sum_le_sum fun V _ => hAllV V E.top E.top X (E.liftWithHigh r₀ X H) indexType indexType hX hX' ?_
          rw [Locality.prob_eq_zero (fun o ho => ho (by rw [hres]))]
          have := E.sc.tauPos
          positivity
      _ = E.siteImage.card * (E.Z ^ (k₁ + 3))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := SliceDecomposition.reps_card_le_Z_sq E
  have he : (E.Z ^ (k₁ + 3))⁻¹ = (E.Z ^ k₁)⁻¹ / E.Z ^ 3 := by
    rw [pow_add, mul_inv, div_eq_mul_inv]
  have hk : 0 < (E.Z ^ k₁)⁻¹ := by positivity
  have hZCubePos : 0 < E.Z ^ 3 := by positivity
  have hsum : (2 + (E.siteImage.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ ≤ (E.Z ^ k₁)⁻¹ := by
    rw [he, ← mul_div_assoc, div_le_iff₀ hZCubePos]
    have hZ2 : 2 + (E.siteImage.card : ℝ) ≤ E.Z ^ 3 := by nlinarith
    nlinarith
  calc dist (E.restrictedGather (E.weight3 v) E.top X) (E.restrictedGather (E.weight3 v) E.top (E.liftWithHigh r₀ X H))
      ≤ dist (E.restrictedGather (E.weight3 v) E.top X) (coneSum E.siteImage fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) E.top X) +
          dist (coneSum E.siteImage fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) E.top X)
            (coneSum E.siteImage fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) E.top (E.liftWithHigh r₀ X H)) +
          dist (coneSum E.siteImage fun V => E.restrictedGather (E.weight3 (E.restrictToClass v V)) E.top (E.liftWithHigh r₀ X H))
            (E.restrictedGather (E.weight3 v) E.top (E.liftWithHigh r₀ X H)) := dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k₁ + 3))⁻¹ + E.siteImage.card * (E.Z ^ (k₁ + 3))⁻¹ + (E.Z ^ (k₁ + 3))⁻¹ := by
        rw [dist_comm _ (E.restrictedGather (E.weight3 v) E.top (E.liftWithHigh r₀ X H))]
        gcongr
    _ = (2 + (E.siteImage.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ := by ring
    _ ≤ (E.Z ^ k₁)⁻¹ := hsum

theorem gram_le_of_disjoint_fibers (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₀ : ℕ) (f f' : DepthProfile L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.disjointSupports f f' →
      ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.classMass f V ≤ r₀) → (∀ V, E.classMass f' V ≤ r₀) →
      (∀ i, IsAdmissibleExtension E.w E.sc m (q i)) → (∀ i, E.AdmissibleModulus m r₀ (q i)) → E.jointlyNondegenerate X →
      pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q X)) (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + κ + 4)
  obtain ⟨c₂, hR⟩ := weight_stability_of_level_bound hH k₂
  obtain ⟨c₃, hO⟩ := trace_zero_on_real_span hH κ (k + κ + 4)
  obtain ⟨c₄, hLiftTop2⟩ := SliceDecomposition.lift_top3 (L := L)
  obtain ⟨cAdmissible, hAdmissible37⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  obtain ⟨c₆, hN⟩ := norm_transfer_gather_sum_le (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + cAdmissible + c₆, fun E hE ι _ _ m r₀ f f' q _ X hι hm1 hMLeZ3 hmn hf hf' hap hLayoutSizeLe htSpec hts'
    hadm hQGood2 hX => ?_⟩
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hCardAux9 : ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ) ≤ E.Z ^ 3 := hLayoutSizeLe
  set r₁ := min r₀ (E.total_layout_size_le f + E.total_layout_size_le f') with hROneDef
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) hCardAux9
  have hQValidAtROne : ∀ i, E.AdmissibleModulus m r₁ (q i) := fun i => height_approximation_of_le E (hQGood2 i) (min_le_left _ _)
  have hFBoundROne : ∀ V, E.classMass f V ≤ r₁ := fun V =>
    le_min (htSpec V) ((fibre_sum_le_total_size E f V).trans (Nat.le_add_right _ _))
  have hFPrimeBoundROne : ∀ V, E.classMass f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((fibre_sum_le_total_size E f' V).trans (Nat.le_add_left _ _))
  have hBoundedMaps : ∀ g : DepthProfile L, (∀ τ j, g τ j ≤ m) → (∀ V, E.classMass g V ≤ r₁) →
      E.liftStable m r₁ (E.Z ^ k₂)⁻¹ (E.weightLevelSet g) := by
    intro g hg hgs
    have h := hR E (hE.mono (by omega)) m r₁ (levelIndicator3 g) g hm1 hMLeZ3 hmn hr₁ hg
      (by rw [weight_level_indicator]; exact SliceDecomposition.hMapLevels E hg) (by rw [weight_level_indicator]; exact fun _ _ _ => le_rfl) hgs
    rwa [weight_level_indicator] at h
  obtain ⟨coords3, hXs, hDistLe24⟩ := hLiftTop2 E (hE.mono (by omega)) m r₁ q X hr₁ hQValidAtROne hX
  have hXNondeg9 : ∀ i, Uniform2 (X i) := (nondegenerate_family_iff.1 hX).1
  have hNondegX : ∀ i, Uniform2 (coords3 i) := (nondegenerate_family_iff.1 hXs).1
  have hY : ∀ i, E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := fun i => (hQGood2 i).1.trans (modulus_le_top E (hQGood2 i))
  have hFin3 : ∀ i : ι, E.AdmissibleModulus m r₁ E.top := fun i => SliceDecomposition.admissible_top_of_admissible E hr₁ (hY i)
  have hTopValid2 : ∀ i : ι, E.AdmissibleModulus m (E.total_layout_size_le f + E.total_layout_size_le f') E.top := fun i => SliceDecomposition.admissible_top_of_admissible E hCardAux9 (hY i)
  have hAdmissibleTop : ∀ i : ι, IsAdmissibleExtension E.w E.sc m E.top := fun i =>
    hAdmissible37 E (hE.mono (by omega)) m r₁ E.top hm1 hMLeZ3 hmn hr₁ (hFin3 i)
  have hpr : ∀ i, prob (fun o => E.upper_companion r₁ (X i) o ≠ E.upper_companion r₁ (coords3 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have := E.sc.tauPos
    refine le_trans (le_of_eq ?_) ((hDistLe24 i).trans (by linarith))
    exact Locality.prob_congr fun o => ne_comm
  have hForAllG : ∀ g : DepthProfile L, (∀ τ j, g τ j ≤ m) → (∀ V, E.classMass g V ≤ r₁) →
      dist (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet g) q X)) (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet g) (fun _ => E.top) coords3)) ≤
        (E.Z ^ (k + κ + 4))⁻¹ := fun g hg hgs =>
    hM E (hE.mono (by omega)) m r₁ (fun _ => E.weightLevelSet g) q (fun _ => E.top) X coords3 hι
      (fun i => ⟨hm1, hmn, hMLeZ3, SliceDecomposition.hMapLevels E hg, hadm i⟩)
      (fun i => ⟨hm1, hmn, hMLeZ3, SliceDecomposition.hMapLevels E hg, hAdmissibleTop i⟩) (fun _ => hBoundedMaps g hg hgs) hQValidAtROne hFin3 hX hXs hpr
  have hOneLeCardD2 := hForAllG f hf hFBoundROne
  have hPowDvd := hForAllG f' hf' hFPrimeBoundROne
  have ho := hO E (hE.mono (by omega)) m f f' (fun _ => E.top) coords3 hι hm1 hMLeZ3 hmn hf hf' hap hLayoutSizeLe hAdmissibleTop hTopValid2 hXs
  have hn1 := hN E (hE.mono (by omega)) m (fun _ => E.weightLevelSet f) q X
    (fun i => ⟨hm1, hmn, hMLeZ3, SliceDecomposition.hMapLevels E hf, hadm i⟩) hXNondeg9
  have hn2 := hN E (hE.mono (by omega)) m (fun _ => E.weightLevelSet f') (fun _ => E.top) coords3
    (fun i => ⟨hm1, hmn, hMLeZ3, SliceDecomposition.hMapLevels E hf', hAdmissibleTop i⟩) hNondegX
  exact gram_le_of_close_approximants E hι _ _ _ _ hOneLeCardD2 hPowDvd hn1 hn2 ho

theorem gram_le_of_matrix_agreement (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r₀ : ℕ) (f f' : DepthProfile L) (a c : Option μ → GaloisWeightFamily L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), G = 1 ∨ G = augmentedMatrix6 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.disjointSupports f f' →
      ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.classMass f V ≤ r₀) → (∀ V, E.classMass f' V ≤ r₀) →
      (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, E.SizeParams m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.weightLevelSet f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.weightLevelSet f' τ j μ') →
      (∀ i, E.AdmissibleModulus m r₀ (q i)) → (∀ i, E.AdmissibleModulus m r₀ (q' i)) → E.jointlyNondegenerate X → E.jointlyNondegenerate W →
      (∀ i, prob (fun ω => E.upper_companion r₀ (W i) ω ≠ E.matrixCombine G r₀ X i ω) ≤ E.sc.τ / 16) →
      pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + κ + 4)
  obtain ⟨k₃, c₂, hStep⟩ := profile_stability_of_le (L := L) k₂
  obtain ⟨c₃, hR⟩ := weight_stability_of_level_bound hH k₃
  obtain ⟨c₄, hO⟩ := gram_bound_of_change_of_variables hH κ (k + κ + 4)
  obtain ⟨cAdmissible, hLiftTop2⟩ := SliceDecomposition.lift_top3 (L := L)
  obtain ⟨c₆, hAdmissible37⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  obtain ⟨normalizationConst, hN⟩ := norm_transfer_gather_sum_le (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + cAdmissible + c₆ + normalizationConst, fun E hE μ _ _ m r₀ f f' a c G q q' _ _ X W hG hι hm1 hMLeZ3 hmn hf hf'
    hap hLayoutSizeLe htSpec hts' hFa hFc hale hcle hQGood2 hQPrimeSpec2 hX hW hres => ?_⟩
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hCardAux9 : ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ) ≤ E.Z ^ 3 := hLayoutSizeLe
  set r₁ := min r₀ (E.total_layout_size_le f + E.total_layout_size_le f') with hROneDef
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) hCardAux9
  have hQValidAtROne : ∀ i, E.AdmissibleModulus m r₁ (q i) := fun i => height_approximation_of_le E (hQGood2 i) (min_le_left _ _)
  have hQPrimeValidAtROne : ∀ i, E.AdmissibleModulus m r₁ (q' i) := fun i => height_approximation_of_le E (hQPrimeSpec2 i) (min_le_left _ _)
  have hFBoundROne : ∀ V, E.classMass f V ≤ r₁ := fun V =>
    le_min (htSpec V) ((fibre_sum_le_total_size E f V).trans (Nat.le_add_right _ _))
  have hFPrimeBoundROne : ∀ V, E.classMass f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((fibre_sum_le_total_size E f' V).trans (Nat.le_add_left _ _))
  have hBoundedMaps : ∀ g : DepthProfile L, (∀ τ j, g τ j ≤ m) → (∀ V, E.classMass g V ≤ r₁) →
      ∀ b : GaloisWeightFamily L, GaloisWeightFamily.On2 E.g m b → (∀ τ j μ', b τ j μ' ≤ E.weightLevelSet g τ j μ') → E.liftStable m r₁ (E.Z ^ k₂)⁻¹ b := by
    intro g hg hgs b hb hbg
    have h := hR E (hE.mono (by omega)) m r₁ (levelIndicator3 g) g hm1 hMLeZ3 hmn hr₁ hg
      (by rw [weight_level_indicator]; exact SliceDecomposition.hMapLevels E hg) (by rw [weight_level_indicator]; exact fun _ _ _ => le_rfl) hgs
    rw [weight_level_indicator] at h
    exact hStep E (hE.mono (by omega)) m r₁ b (E.weightLevelSet g) hm1 hMLeZ3 hmn hb (SliceDecomposition.hMapLevels E hg) hr₁ hbg h
  obtain ⟨coords3, hXs, hDistLe24⟩ := hLiftTop2 E (hE.mono (by omega)) m r₁ q X hr₁ hQValidAtROne hX
  obtain ⟨hWs, hWsSpec⟩ := SliceDecomposition.linear_comb_nondegenerate_and_reduce E G coords3 hG hXs
  set transformedFamily : Option μ → SampleDomain → ResidueVector E.w.D E.top := fun i ω => ∑ j, G i j • coords3 j ω with hWFamilyDef
  have hXNondeg9 : ∀ i, Uniform2 (X i) := (nondegenerate_family_iff.1 hX).1
  have hWFamilyNondeg : ∀ i, Uniform2 (transformedFamily i) := (nondegenerate_family_iff.1 hWs).1
  have hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := (hQGood2 none).1.trans (modulus_le_top E (hQGood2 none))
  have hFin3 : E.AdmissibleModulus m r₁ E.top := SliceDecomposition.admissible_top_of_admissible E hr₁ hY
  have hTopValid2 : E.AdmissibleModulus m (E.total_layout_size_le f + E.total_layout_size_le f') E.top := SliceDecomposition.admissible_top_of_admissible E hCardAux9 hY
  have hAdmissibleTop : IsAdmissibleExtension E.w E.sc m E.top := hAdmissible37 E (hE.mono (by omega)) m r₁ E.top hm1 hMLeZ3 hmn hr₁ hFin3
  have hτ := E.sc.tauPos
  have hCompanionMismatch : ∀ i, prob (fun o => E.upper_companion r₁ (X i) o ≠ E.upper_companion r₁ (coords3 i) o) ≤ E.sc.τ / 32 := fun i =>
    le_trans (le_of_eq (Locality.prob_congr fun o => ne_comm)) (hDistLe24 i)
  have hWDisagreementBound : ∀ i, prob (fun o => E.upper_companion r₁ (W i) o ≠ E.upper_companion r₁ (transformedFamily i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hWMismatch : prob (fun o => E.upper_companion r₁ (W i) o ≠ E.matrixCombine G r₁ X i o) ≤ E.sc.τ / 16 :=
      le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o ho h' =>
        ho (matrix_companion_eq_of_le E G (r := r₀) (r' := r₁) (min_le_left _ _) (W i) X i o h')) (hres i)
    have hTransformMismatch : prob (fun o => E.matrixCombine G r₁ X i o ≠ E.matrixCombine G r₁ coords3 i o) ≤ E.sc.τ / 16 := by
      refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => E.upper_companion r₁ (X i) o ≠ E.upper_companion r₁ (coords3 i) o)
        (C := fun o => E.upper_companion r₁ (X none) o ≠ E.upper_companion r₁ (coords3 none) o) fun o h1 h2 => ?_) ?_
      · push_neg at h1 h2
        refine not_not.2 (matrix_companion_congr E G r₁ X coords3 i o fun j hj => ?_)
        rcases col_eq_row_or_none_of_ne_zero hG i j hj with rfl | rfl
        · exact h1
        · exact h2
      · linarith [hCompanionMismatch i, hCompanionMismatch none]
    have hWr : ∀ o, E.upper_companion r₁ (transformedFamily i) o = E.matrixCombine G r₁ coords3 i o := fun o => by rw [hWsSpec r₁ hr₁ i]
    refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or
      (B := fun o => E.upper_companion r₁ (W i) o ≠ E.matrixCombine G r₁ X i o)
      (C := fun o => E.matrixCombine G r₁ X i o ≠ E.matrixCombine G r₁ coords3 i o) fun o h1 h2 => ?_) ?_
    · push_neg at h1 h2
      push_neg
      rw [hWr o, h1, h2]
    · linarith
  have hTopSizeParams : ∀ i, E.SizeParams m (a i) E.top := fun i => ⟨hm1, hmn, hMLeZ3, (hFa i).2.2.2.1, hAdmissibleTop⟩
  have hcAdmissible : ∀ i, E.SizeParams m (c i) E.top := fun i => ⟨hm1, hmn, hMLeZ3, (hFc i).2.2.2.1, hAdmissibleTop⟩
  have hOneLeCardD2 := hM E (hE.mono (by omega)) m r₁ a q (fun _ => E.top) X coords3 hι hFa hTopSizeParams
    (fun i => hBoundedMaps f hf hFBoundROne (a i) (hFa i).2.2.2.1 (hale i)) hQValidAtROne (fun _ => hFin3) hX hXs
    (fun i => le_trans (le_of_eq (Locality.prob_congr fun o => Iff.rfl)) ((hCompanionMismatch i).trans (by linarith)))
  have hPowDvd := hM E (hE.mono (by omega)) m r₁ c q' (fun _ => E.top) W transformedFamily hι hFc hcAdmissible
    (fun i => hBoundedMaps f' hf' hFPrimeBoundROne (c i) (hFc i).2.2.2.1 (hcle i)) hQPrimeValidAtROne (fun _ => hFin3) hW hWs hWDisagreementBound
  have ho := hO E (hE.mono (by omega)) m f f' a c G (fun _ => E.top) (fun _ => E.top) coords3 transformedFamily hG hι hm1 hMLeZ3 hmn hf hf'
    hap hLayoutSizeLe hTopSizeParams hcAdmissible hale hcle (fun _ => hTopValid2) (fun _ => hTopValid2) hXs hWs (fun i => by
      rw [Locality.prob_eq_zero fun o h' => h' (by rw [hWsSpec _ hCardAux9 i])]
      positivity)
  have hn1 := hN E (hE.mono (by omega)) m a q X hFa hXNondeg9
  have hn2 := hN E (hE.mono (by omega)) m c (fun _ => E.top) transformedFamily hcAdmissible hWFamilyNondeg
  exact gram_le_of_close_approximants E hι _ _ _ _ hOneLeCardD2 hPowDvd hn1 hn2 ho

theorem sum_fiber_busemann_le_total (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r₀ q : ℕ) [NeZero q] (v : WeightProfile L) (f : DepthProfile L) (X : SampleDomain → ResidueVector E.w.D q) (n : E.S.X), 1 ≤ m →
      (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 → (∀ τ j, f τ j ≤ m) → GaloisWeightFamily.On2 E.g m (E.weight3 v) →
      (∀ τ j μ, E.weight3 v τ j μ ≤ E.weightLevelSet f τ j μ) → (∀ V, E.classMass f V ≤ r₀) → IsAdmissibleExtension E.w E.sc m q →
      E.AdmissibleModulus m r₀ q → Uniform2 X → E.S.volume3 n = 0 → dist n ImportedChain.o ≤ E.A * E.Z ^ 2 →
      ∑ V ∈ E.siteImage, E.S.b (E.ℛ.evalOrZero (E.weight3 (E.restrictToClass v V)) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weight3 v) q X) n := by
  classical
  intro k
  obtain ⟨k', c₁, hG⟩ := SliceDecomposition.pairing_superadditive_of_small_gram (L := L) (k + 3)
  obtain ⟨c₂, hO⟩ := gram_le_of_matrix_agreement hH 0 k'
  refine ⟨c₁ + c₂ + k + 8, fun E hE m r₀ q _ v f X n hm1 hMLeZ3 hmn hr hf hWitness hvf htSpec hadm hQGood2 hX hn hdn => ?_⟩
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hcR : k + 8 ≤ E.depth6 := le_trans (by omega) hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + k + 8 ≠ 0)) hE.2.1
  have hβ : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  have hOneLeBeta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  set δ := E.g.β * (E.Z ^ (k + 3))⁻¹ with hδ
  have hbZero : E.S.b 0 n = 0 := by
    have h := E.S.stageFactor.busemann_smul_shift (0 : ℝ≥0) 0 (0 : E.w.W.M.F) n
    rw [Filtration2.translate_zero, MetricCone.zero_smul2] at h
    simpa using h
  have hCubeBound : E.Z ^ 3 / 4 ≤ E.Z ^ 3 / 2 := by have := pow_pos hZPos 3; linarith
  have step : ∀ (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ A →
      E.S.b (E.ℛ.evalOrZero (E.weight3 (SliceDecomposition.restrictWeights2 E v A)) q X) n +
          E.S.b (E.ℛ.evalOrZero (E.weight3 (E.restrictToClass v V)) q X) n - 2 * δ ≤
        E.S.b (E.ℛ.evalOrZero (E.weight3 (SliceDecomposition.restrictWeights2 E v (insert V A))) q X) n := by
    intro A V hV
    have hWeightBounded : GaloisWeightFamily.On2 E.g m (E.weight3 (E.restrictToClass v V)) := by
      rw [← SliceDecomposition.restrict_weights_singleton]; exact SliceDecomposition.profile_on_weight_restrict E hWitness _
    have hWeightLeProfile : ∀ τ j μ', E.weight3 (E.restrictToClass v V) τ j μ' ≤ E.weightLevelSet (SliceDecomposition.sliceScheme E f V) τ j μ' :=
      fun τ j μ' => by
        rw [← SliceDecomposition.restrict_weights_singleton]; exact SliceDecomposition.weight_restrict_le_level_set E hvf {V} τ j μ'
    have hWeightSumBounded : GaloisWeightFamily.On2 E.g m (E.weight3 (SliceDecomposition.restrictWeights2 E v A) + E.weight3 (E.restrictToClass v V)) := by
      rw [← SliceDecomposition.weight_restrict_insert E v hV]; exact SliceDecomposition.profile_on_weight_restrict E hWitness _
    rw [SliceDecomposition.weight_restrict_insert E v hV]
    set a := E.weight3 (SliceDecomposition.restrictWeights2 E v A)
    set b := E.weight3 (E.restrictToClass v V)
    have hABounded : GaloisWeightFamily.On2 E.g m a := SliceDecomposition.profile_on_weight_restrict E hWitness A
    have hBBounded : GaloisWeightFamily.On2 E.g m b := hWeightBounded
    have hFa : E.SizeParams m a q := ⟨hm1, hmn, hMLeZ3, hABounded, hadm⟩
    have hbAdmissible : E.SizeParams m b q := ⟨hm1, hmn, hMLeZ3, hBBounded, hadm⟩
    have hRestrictionLeM : ∀ τ j, SliceDecomposition.restrictScheme E f A τ j ≤ m := fun τ j => (restricted_scheme_le E f A τ j).trans (hf τ j)
    have hSingleLeM : ∀ τ j, SliceDecomposition.sliceScheme E f V τ j ≤ m := fun τ j => (restricted_scheme_le E f {V} τ j).trans (hf τ j)
    have htA := SliceDecomposition.total_size_le_cube_div_four E hMLeZ3 hRestrictionLeM
    have htV := SliceDecomposition.total_size_le_cube_div_four E hMLeZ3 hSingleLeM
    have hLayoutSizeLe : ((E.total_layout_size_le (SliceDecomposition.restrictScheme E f A) + E.total_layout_size_le (SliceDecomposition.sliceScheme E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      push_cast; linarith
    have hRestrictedBound : ∀ W, E.classMass (SliceDecomposition.restrictScheme E f A) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => restricted_scheme_le E f A x.1 x.2) (htSpec W)
    have hSingleBound : ∀ W, E.classMass (SliceDecomposition.sliceScheme E f V) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => restricted_scheme_le E f {V} x.1 x.2) (htSpec W)
    have hConstFamily : E.jointlyNondegenerate (fun _ : Option Empty => X) := by
      let e : ResidueVector E.w.D q ≃ (Option Empty → ResidueVector E.w.D q) :=
        { toFun := fun x _ => x, invFun := fun g => g none, left_inv := fun _ => rfl,
          right_inv := fun g => funext fun i => by cases i with | none => rfl | some e => exact e.elim }
      exact Locality.nondegenerate_comp_equiv hX e
    have hs : ∀ c : GaloisWeightFamily L, E.combinedOutput (fun _ : Option Empty => c) (fun _ => q) (fun _ => X) = E.ℛ.evalOrZero c q X := by
      intro c
      simp [combinedOutput, coneSum]
    have hEmptyEstimate := hO E (hE.mono (by omega)) (μ := Empty) m r₀ (SliceDecomposition.restrictScheme E f A) (SliceDecomposition.sliceScheme E f V)
      (fun _ => a) (fun _ => b) 1 (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp)
      hm1 hMLeZ3 hmn hRestrictionLeM hSingleLeM (SliceDecomposition.restrict_scheme_disjoint_slice E f f hV) hLayoutSizeLe hRestrictedBound hSingleBound (fun _ => hFa) (fun _ => hbAdmissible)
      (fun _ => SliceDecomposition.weight_restrict_le_level_set E hvf A)
      (fun _ => hWeightLeProfile)
      (fun _ => hQGood2) (fun _ => hQGood2) hConstFamily hConstFamily (fun i => by
        rw [Locality.prob_eq_zero fun ω h' => h' (singleton_identity_companion E r₀ X i ω).symm]
        have := E.sc.tauPos
        positivity)
    rw [hs, hs] at hEmptyEstimate
    have hGatherEstimate := hG E (hE.mono (by omega)) m q a b X n hFa hbAdmissible hX
      (SliceDecomposition.overlap_restrict_slice_eq_zero E m v hV) hEmptyEstimate hn hdn
    have haSpec : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hABounded⟩
    have hbSpec : ShiftChainCondition E.w E.sc E.depth6 E.B m b := ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hBBounded⟩
    have hSumCondition : ShiftChainCondition E.w E.sc E.depth6 E.B m (a + b) := by
      exact ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hWeightSumBounded⟩
    have hd := ZetaTheory.RealizationSystem.dist_gather_add_box_le E.ℛ (by omega) haSpec hbSpec hSumCondition hadm hX
    have hlip := ZeroEstimates.LevelData.abs_b_sub_le_dist_centered E.S.stageFactor (E.ℛ.evalOrZero (a + b) q X)
      (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X) hn
    have hGatherAddDist : dist (E.ℛ.evalOrZero (a + b) q X).center2 (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X).center2 ≤ E.sc.e * E.sc.T ^ 2 :=
      le_trans (AuxiliaryTheory.Filtration2.dist_truncation_le E.S.stageFactor.mass_eq_one _ _) hd
    have hnDistLe : dist n ImportedChain.o ≤ E.g.β * E.Z ^ 3 := by
      rw [hA] at hdn; calc dist n ImportedChain.o ≤ E.g.β * E.Z * E.Z ^ 2 := hdn
        _ = E.g.β * E.Z ^ 3 := by ring
    have hErrorLeDelta : E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ δ := scaled_error_le_beta_inv_pow E k hcR hZT
    have hbDiffBound : |E.S.b (E.ℛ.evalOrZero (a + b) q X) n - E.S.b (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X) n| ≤
        dist (E.ℛ.evalOrZero (a + b) q X).center2 (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X).center2 * dist n ImportedChain.o := hlip
    have hbAddLower : E.S.b (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X) n - δ ≤ E.S.b (E.ℛ.evalOrZero (a + b) q X) n := by
      have h1 := (abs_le.1 hbDiffBound).1
      have h2 : dist (E.ℛ.evalOrZero (a + b) q X).center2 (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X).center2 * dist n ImportedChain.o ≤ δ :=
        le_trans (mul_le_mul hGatherAddDist hnDistLe dist_nonneg (mul_nonneg E.sc.tPowInvPos.le (by positivity))) hErrorLeDelta
      linarith
    linarith
  have key : ∀ A : Finset ((L ≃ₐ[ℚ] L) × ℕ),
      ∑ V ∈ A, E.S.b (E.ℛ.evalOrZero (E.weight3 (E.restrictToClass v V)) q X) n - A.card * (2 * δ) ≤
        E.S.b (E.ℛ.evalOrZero (E.weight3 (SliceDecomposition.restrictWeights2 E v A)) q X) n := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h0 : E.weight3 (SliceDecomposition.restrictWeights2 E v ∅) = 0 := by
        funext τ k μ
        simp [weight3, SliceDecomposition.restrictWeights2]
      rw [h0, E.ℛ.zero, hbZero]
      simp
    | insert V A hV ih =>
      rw [Finset.sum_insert hV, Finset.card_insert_of_notMem hV]
      have := step A V hV
      push_cast
      linarith
  have hk := key E.siteImage
  rw [SliceDecomposition.weight_restrict_all_reps] at hk
  have hfin : (E.siteImage.card : ℝ) * (2 * δ) ≤ E.g.β * (E.Z ^ k)⁻¹ := card_mul_error_le_beta_inv_pow E k hOneLeBeta
  linarith

end ZetaTheory.ZeroDensityData2

end
