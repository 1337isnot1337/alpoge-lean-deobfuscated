/- Reading edition
Bounds the squared norm of a fibre interpolation of table points plus adapted corrections
by an integral bound, combining gram nonnegativity, step cancellation and orthogonality of
low-rank splits over disjoint open windows.
-/

module
public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily

public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily
public import P.Zeta.A.AffineRampGramNonpositivity
public import P.Zeta.F.FibreInterpolationOfRampPoints
public import P.Zeta.S.StepCancellationForBlockFiltration
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.O.OppositeModelPointsAtDistinctResidues
public import P.Zeta.S.StepCancellationOfRampPoints
public import P.Zeta.L.LevelOneBlockGramNonnegativity
public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine
public import P.PrimeCoordinates.F.FibreInterpolationOrthogonalPairs
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.D.DimensionMapsAndProjectiveTransport
public import P.PrimeCoordinates.P.PerturbedProjectiveTripleExtensions
public import P.CoordinateModels.P.PairedLevelFunctionOrder
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
public import P.Zeta.D.DisjointWindowProfileBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}

private theorem table_gram_nonneg (a b : ProfileFamily r) : 0 ≤ tableGram p 1 a b := by
  unfold tableGram ZeroEstimates.Cone.blockMinGram logInner
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun μ => ?_
  positivity

private theorem norm_sq_point_eq_table_gram {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (ι : ℕ ↪ ℕ) (w : IntegralProjectivePoint) :
    norm2 (nodeShellPoint S 1 a (levelOneValues ι r) w) ^ 2 = tableGram p 1 a a := by
  have hU : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate (ι := ι)
  rw [← inner_self]
  exact gram_nodeShellPoint_same S ha ha hU w

private theorem cancels_on_triple_and_steps_add (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    (hWithin4 : withinBounds p (indicatorWeight U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → IntegralProjectivePoint} (hℓ : ∀ v, (ℓ v).weightLevelSet p = v)
    {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : IntegralProjectivePoint) {y : W.M.F}
    (hy : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).IsAdapted W y) :
    cancelsOnTriple (linePointFamily S U lam ι r ℓ) (nodeShellPoint S 1 a (levelOneValues ι r) w ⊞₂ y) ∧
      Filtration2.CancelsOnSteps (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)))
        (nodeShellPoint S 1 a (levelOneValues ι r) w ⊞₂ y) := by
  refine ⟨?_, PrimeWeights.compatible_box (S.tail_props (ι := ι) hWithin4 0 (r + 1)).1.symm
    (cancels_on_steps_of_vanishing_table S hW hUo hUI hWithin4 ha haU w) (cancels_on_steps_of_adapted_copy S hW hUo hUI hWithin4 hy)⟩
  have h1 := cancels_on_triple_of_zero_on_window S (ι := ι) hW hUo hUI hWithin4 hℓ ha haU w
  have h2 := cancels_on_triple_of_adapted S (ι := ι) (r := r) hW hUo hUI hWithin4 hℓ hy
  have hT := linePointFamily_isTripleExtension S (ι := ι) (r := r) hW hUo hUI hWithin4 hℓ
  rw [BinaryValuation.cancelsOnTriple_iff_embedded (p := p)] at h1 h2 ⊢
  have hCoeZeroNeOne : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    intro h
    exact zero_ne_one (OnePoint.coe_injective h)
  have hZeroNeInfty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have hCoeOneNeInfty : ((1 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 1
  exact ⟨PrimeWeights.compatible_box (hT.of_equiv2 _ _ hCoeZeroNeOne) h1.1 h2.1, PrimeWeights.compatible_box (hT.of_equiv2 _ _ hZeroNeInfty) h1.2.1 h2.2.1,
    PrimeWeights.compatible_box (hT.of_equiv2 _ _ hCoeOneNeInfty) h1.2.2 h2.2.2⟩

private theorem gram_ramp_point_nonneg (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → IntegralProjectivePoint} (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {a : ProfileFamily r} (ha : IsDecreasingTable 1 a)
    (hTableCondition : isModuliDominated p a) (w v : OnePoint (ZMod p)) :
    0 ≤ pairing2 (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ w)) (nodeShellPoint S 1 a (levelOneValues ι r) (ℓ v)) := by
  have hU : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate (ι := ι)
  have hUT := StandardDigitPoints.decreasing_profiles_descending_family (r := r) hW hUo hUI
  by_cases hwv : w = v
  · subst hwv
    rw [gram_nodeShellPoint_same S hUT ha hU]
    exact table_gram_nonneg _ _
  · have hc : IntegralProjectivePoint.weightLevelSet p (ℓ v) ≠ IntegralProjectivePoint.weightLevelSet p (ℓ w) := by rw [hℓ, hℓ]; exact Ne.symm hwv
    rw [gram_nodeShellPoint_distinct S hUT ha StandardDigitPoints.ramp_table_dominated.1                             hTableCondition hU hc]
    exact table_gram_nonneg _ _

private theorem gram_fibre_interp_eq_zero2 (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    (hWithin4 : withinBounds p (indicatorWeight U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → IntegralProjectivePoint} (hℓ : ∀ v, (ℓ v).weightLevelSet p = v)
    (N : Finset (OnePoint (ZMod p))) {combined_hypotheses : OnePoint (ZMod p) → ProfileFamily r} (hr : ∀ v, IsDecreasingTable 1 (combined_hypotheses v))
    (hCombinedZero : ∀ v, ∀ i j, ∀ μ ∈ U, combined_hypotheses v i j μ = 0) (hrf : ∀ v, isModuliDominated p (combined_hypotheses v))
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).IsAdapted W (y v))
    (δ σ : ℝ≥0) (w s : OnePoint (ZMod p)) :
    pairing2 (nodeShellPoint S 1 (affineRampTable r U δ σ) (levelOneValues ι r) (ℓ w))
      (fibreInterp p N (fun v => nodeShellPoint S 1 (combined_hypotheses v) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) = 0 := by
  set x : OnePoint (ZMod p) → W.M.F := fun v => nodeShellPoint S 1 (combined_hypotheses v) (levelOneValues ι r) (ℓ v) ⊞₂ y v with hxDef
  set Y := fibreInterp p N x s with hYDef
  set finiteBlockFiltration := S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) with hBlockEq
  set tailFiltration := S.tailPart (indicatorWeight U) lam ι 0 (r + 1) with hTailDef
  have hU : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate (ι := ι)
  obtain ⟨hOpposite, hNatCast, hLogN⟩ := S.tail_props (ι := ι) hWithin4 0 (r + 1)
  have hBlockSupport : SupportedOn (initialCoordSet (p ^ (0 + 1)) ι (r + 1)) finiteBlockFiltration := LowBlockEstimates.block_element_supported_initial S hWithin4.pf le_rfl
  have hBlockSpec : InFixedPolar finiteBlockFiltration := by
    rw [hBlockEq, LowBlockEstimates.block_element_low_eq_box_sum S hWithin4.pf]
    exact (LowBlockEstimates.box_sum_polar_fixed_initial (fun l => LowBlockEstimates.cone_generators_stepLevel S hWithin4.pf (LowBlockEstimates.nondegenerate_basis l)) (r + 1)).1
  have hBlockAddTailZero : finiteBlockFiltration ⊞₂ tailFiltration = 0 := hOpposite
  have hTailAddBlockZero : tailFiltration ⊞₂ finiteBlockFiltration = 0 := by rw [box_comm]; exact hBlockAddTailZero
  have hGramBothZero : ∀ v ∈ N, pairing2 (x v) finiteBlockFiltration = 0 ∧ pairing2 (x v) tailFiltration = 0 := by
    intro v hWitness
    obtain ⟨-, hXZ, hyz⟩ := cancellation_and_gram_of_adapted (DigitPartitions.is_opposite_symm hOpposite) ⟨hNatCast, DigitPartitions.copySupport_on_iff.2 hLogN⟩
      ⟨hBlockSpec, DigitPartitions.copySupport_on_iff.2 hBlockSupport⟩ (hy v hWitness)
    have t1 := ZetaTheory.LevelOneGramNonneg.gram_vanishing_block_nonneg S (ι := ι) hWithin4 (hr v) (hCombinedZero v) (ℓ v)
    have t2 := ZetaTheory.LevelOneGramNonneg.gram_tail_part_nonneg_of_vanish_on S (ι := ι) hWithin4 (hr v) (hCombinedZero v) (ℓ v)
    change 0 ≤ pairing2 (nodeShellPoint S 1 (combined_hypotheses v) (levelOneValues ι r) (ℓ v)) finiteBlockFiltration at t1
    change 0 ≤ pairing2 (nodeShellPoint S 1 (combined_hypotheses v) (levelOneValues ι r) (ℓ v)) tailFiltration at t2
    have b1 := inner_box_left_of_compatible finiteBlockFiltration (nodeShellPoint S 1 (combined_hypotheses v) (levelOneValues ι r) (ℓ v)) (y v)
    have b2 := inner_box_left_of_compatible tailFiltration (nodeShellPoint S 1 (combined_hypotheses v) (levelOneValues ι r) (ℓ v)) (y v)
    have o := inner_add_nonpos_of_box_eq_zero hBlockAddTailZero (x v)
    rw [inner_comm finiteBlockFiltration, inner_comm finiteBlockFiltration, inner_comm finiteBlockFiltration] at b1
    rw [inner_comm tailFiltration, inner_comm tailFiltration, inner_comm tailFiltration] at b2
    rw [inner_comm] at hXZ hyz
    constructor <;> linarith
  have hGramYBlockZero : pairing2 Y finiteBlockFiltration = 0 := ProjectiveGram.gram_projective_op_eq_zero hBlockAddTailZero hGramBothZero s
  have hGramYTailZero : pairing2 Y tailFiltration = 0 := ProjectiveGram.gram_projective_op_eq_zero hTailAddBlockZero (fun v hWitness => (hGramBothZero v hWitness).symm) s
  obtain ⟨w', hw'⟩ : ∃ w' : OnePoint (ZMod p), w' ≠ w := by
    by_cases hs : w = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, Ne.symm hs⟩
  have hGramModelNonneg : ∀ u : OnePoint (ZMod p), ∀ v ∈ N, 0 ≤ pairing2 (x v) (StandardDigitPoints.point2 S U lam ι r (ℓ u)) := by
    intro u v hWitness
    have e1 := gram_ramp_point_nonneg S hW hUo hUI ι hℓ (hr v) (hrf v) u v
    have e2 : pairing2 (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ u)) (y v) = 0 :=
      gram_eq_zero_of_on_adapted (nodeShellPoint_inFixedPolar S (StandardDigitPoints.decreasing_profiles_descending_family hW hUo hUI) hU _) (DisjointWindowProfiles.node_value_on_initial_copy_support S (StandardDigitPoints.decreasing_profiles_descending_family hW hUo hUI) ι _)
        (hy v hWitness)
    have b1 := inner_box_left_of_compatible (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ u)) (nodeShellPoint S 1 (combined_hypotheses v) (levelOneValues ι r) (ℓ v)) (y v)
    have b2 := inner_box_left_of_compatible (x v) (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ u)) (((r : ℝ≥0) / 2) • tailFiltration)
    rw [inner_smul_right2, (hGramBothZero v hWitness).2, mul_zero] at b2
    rw [inner_comm (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ u)) (x v)] at b1
    change _ ≤ pairing2 (x v) (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • tailFiltration) at b2
    have : pairing2 (x v) (StandardDigitPoints.point2 S U lam ι r (ℓ u)) =
        pairing2 (x v) (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • tailFiltration) := rfl
    linarith
  have hImagesNe : IntegralProjectivePoint.weightLevelSet p (ℓ w) ≠ IntegralProjectivePoint.weightLevelSet p (ℓ w') := by rw [hℓ, hℓ]; exact Ne.symm hw'
  have hModelBoxZero : StandardDigitPoints.point2 S U lam ι r (ℓ w) ⊞₂ StandardDigitPoints.point2 S U lam ι r (ℓ w') = 0 :=
    StandardDigitPoints.point_models_opposite S hW hUo hUI hWithin4 hImagesNe
  have hModelGramZero : pairing2 Y (StandardDigitPoints.point2 S U lam ι r (ℓ w)) = 0 := by
    refine ProjectiveGram.gram_projective_op_eq_zero hModelBoxZero (fun v hWitness => ?_) s
    have a1 := hGramModelNonneg w v hWitness
    have a2 := hGramModelNonneg w' v hWitness
    have o := inner_add_nonpos_of_box_eq_zero hModelBoxZero (x v)
    constructor <;> linarith
  have hOrthogonal : Orthogonal2 tailFiltration finiteBlockFiltration Y := by
    have hk := fibre_interp_cancels_on_steps (C := N) (z := x) (Filtration2.IsOpposite.symm hOpposite)
      (fun v hWitness => (cancels_on_triple_and_steps_add S hW hUo hUI hWithin4 ι hℓ (hr v) (hCombinedZero v) (ℓ v) (hy v hWitness)).2) s
    exact (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero (Filtration2.IsOpposite.symm hOpposite) Y).1 hk
  have hTailBlockRelation : Orthogonal2 tailFiltration finiteBlockFiltration (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ w)) :=
    (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero (Filtration2.IsOpposite.symm hOpposite) _).1 (StandardDigitPoints.ramp_point_cancels_on_steps S hW hUo hUI hWithin4 (ℓ w))
  have hGramZero4 : pairing2 Y (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ w)) = 0 := by
    have h := Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero hTailAddBlockZero ((r : ℝ≥0) / 2)) (hTailBlockRelation.smul_left2 _) (hOrthogonal.smul_left2 _)
    have e : pairing2 Y (StandardDigitPoints.point2 S U lam ι r (ℓ w)) =
        pairing2 Y (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ w) ⊞₂ ((r : ℝ≥0) / 2) • tailFiltration) := rfl
    rw [← e, hModelGramZero, inner_smul_right2, hGramYTailZero, mul_zero, add_zero] at h
    exact h.symm
  rw [DisjointWindowProfiles.affine_window_node_decomposition S hW hUo hUI hWithin4 ι δ σ (ℓ w), inner_comm]
  have h := Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero hBlockAddTailZero (σ - δ * (r : ℝ≥0) / 2)) ((hTailBlockRelation.symm.smul δ).smul_left2 _)
    (hOrthogonal.symm.smul_left2 _)
  rw [h, inner_smul_right2, inner_smul_right2, hGramZero4, hGramYBlockZero, mul_zero, mul_zero, add_zero]

theorem fibre_interp_norm_sq_le_bound (hW : ZeroEstimates.StandardWindowConventions) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ admissibleWindow p ∧ ∃ lam : ℝ≥0, withinBounds p (indicatorWeight (U k)) lam)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p)))
    (a b : OnePoint (ZMod p) → κ → ℝ≥0) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v)
    {Δ : Type} {Z' : SampleDomain → Δ} (hZ' : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).isLocalOffBlock Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k, a v k • indicatorWeight (U k)))
            (ZeroEstimates.Cone.prefixProfile 1 (∑ k, b v k • indicatorWeight (U k)))) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (∑ k, a v k • indicatorWeight (U k)))
        (fun v => ZeroEstimates.Cone.prefixProfile 1 (∑ k, b v k • indicatorWeight (U k))) 0 + norm2 (fibreInterp p N y s) ^ 2 := by
  classical
  have hUo : ∀ k, IsOpen (U k) ∧ U k ⊆ admissibleWindow p := fun k => ⟨(hU k).1, (hU k).2.1⟩
  have hoff : ∀ v ∈ N, (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).IsAdapted W (y v) := fun v hWitness => Invariant2.agreeOff (hy v hWitness) hZ'
  have hWeightedSumProps : ∀ (c : κ → ℝ≥0) (T : Finset κ), Measurable (∑ k ∈ T, c k • indicatorWeight (U k)) ∧
      ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, c k • indicatorWeight (U k)) μ ≤ B := fun c T => DisjointWindowProfiles.window_sum_measurable_bounded U hUo c T
  have hSumConeSpec : ∀ (v : OnePoint (ZMod p)) (T : Finset κ),
      IsDecreasingTable 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ T, a v k • indicatorWeight (U k))) (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ T, b v k • indicatorWeight (U k)))) :=
    fun v T => DisjointWindowProfiles.bounded_measurable_profile_combination (hWeightedSumProps (a v) T).1 (hWeightedSumProps (b v) T).1 (hWeightedSumProps (a v) T).2 (hWeightedSumProps (b v) T).2
  have key : ∀ T : Finset κ,
      norm2 (fibreInterp p N (fun v => nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ T, a v k • indicatorWeight (U k)))
        (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ T, b v k • indicatorWeight (U k)))) (levelOneValues ι r) (ℓ v) ⊞₂ y v) s) ^ 2 =
      ∑ k ∈ T, tableGram p 1 (affineRampTable r (U k) (limitDensity N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (affineRampTable r (U k) (limitDensity N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) +
        norm2 (fibreInterp p N y s) ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hU' : Uniform2 (levelOneValues (p := p) ι r) := StandardDigitPoints.digit_coords_nondegenerate (ι := ι)
      have e0 : ∀ v ∈ N, nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ (∅ : Finset κ), a v k • indicatorWeight (U k)))
          (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ (∅ : Finset κ), b v k • indicatorWeight (U k)))) (levelOneValues ι r) (ℓ v) ⊞₂ y v = y v := by
        intro v _
        have ht : hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ (∅ : Finset κ), a v k • indicatorWeight (U k)))
            (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ (∅ : Finset κ), b v k • indicatorWeight (U k))) =
            (0 : ℝ≥0) • hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ (∅ : Finset κ), a v k • indicatorWeight (U k)))
              (ZeroEstimates.Cone.prefixProfile 1 (∑ k ∈ (∅ : Finset κ), b v k • indicatorWeight (U k))) := by
          funext i j μ
          simp [hLimitLeft, ZeroEstimates.Cone.prefixProfile]
        rw [ht, windowTerm_smul S (hSumConeSpec v ∅) 0 hU', MetricCone.zero_smul2, box_comm, box_zero]
      rw [projective_op_congr e0 s]
      simp
    | insert k T hk ih =>
      obtain ⟨lam, hWithin4⟩ := (hU k).2.2
      set combined_hypotheses : OnePoint (ZMod p) → ProfileFamily r := fun v => hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ j ∈ T, a v j • indicatorWeight (U j)))
        (ZeroEstimates.Cone.prefixProfile 1 (∑ j ∈ T, b v j • indicatorWeight (U j))) with hRest
      have hr : ∀ v, IsDecreasingTable 1 (combined_hypotheses v) := fun v => hSumConeSpec v T
      have hCombinedZero : ∀ v, ∀ i j, ∀ μ ∈ U k, combined_hypotheses v i j μ = 0 := by
        intro v i j μ hμ
        simp only [hRest, hLimitLeft, ZeroEstimates.Cone.prefixProfile]
        split_ifs
        · simp only [Pi.add_apply, Pi.smul_apply, DisjointWindowProfiles.window_sum_zero_on_omitted_set U hdisj (a v) hk μ hμ,
            DisjointWindowProfiles.window_sum_zero_on_omitted_set U hdisj (b v) hk μ hμ, add_zero]
          exact smul_zero _
        · simp
      have hrf : ∀ v, isModuliDominated p (combined_hypotheses v) := fun v => DisjointWindowProfiles.affine_profile_order _ _
      set x : OnePoint (ZMod p) → W.M.F := fun v => nodeShellPoint S 1 (combined_hypotheses v) (levelOneValues ι r) (ℓ v) ⊞₂ y v with hx
      have hSingleConeSpec : ∀ v, IsDecreasingTable 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (a v k • indicatorWeight (U k))) (ZeroEstimates.Cone.prefixProfile 1 (b v k • indicatorWeight (U k)))) := by
        intro v
        have h := hSumConeSpec v {k}
        simpa using h
      have e1 : ∀ v ∈ N, nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 (∑ j ∈ insert k T, a v j • indicatorWeight (U j)))
          (ZeroEstimates.Cone.prefixProfile 1 (∑ j ∈ insert k T, b v j • indicatorWeight (U j)))) (levelOneValues ι r) (ℓ v) ⊞₂ y v =
          nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 ((fun v => a v k) v • indicatorWeight (U k)))
            (ZeroEstimates.Cone.prefixProfile 1 ((fun v => b v k) v • indicatorWeight (U k)))) (levelOneValues ι r) (ℓ v) ⊞₂ x v := by
        intro v hWitness
        rw [Finset.sum_insert hk, Finset.sum_insert hk, DisjointWindowProfiles.affine_profile_add]
        exact DisjointWindowProfiles.splitPowerCoordinates S (hSingleConeSpec v) (hr v) ι (ℓ v) (hoff v hWitness)
      have hkx : ∀ v ∈ N, cancelsOnTriple (linePointFamily S (U k) lam ι r ℓ) (x v) := fun v hWitness =>
        (cancels_on_triple_and_steps_add S hW (hU k).1 (hU k).2.1 hWithin4 ι hℓ (hr v) (hCombinedZero v) (ℓ v) (hoff v hWitness)).1
      have hTailBlockCancels : ∀ v ∈ N, Filtration2.CancelsOnSteps (S.tailPart (indicatorWeight (U k)) lam ι 0 (r + 1)) (S.finiteBlockFiltration (indicatorWeight (U k)) ι (low p 0 (r + 1))) (x v) :=
        fun v hWitness => (cancels_on_triple_and_steps_add S hW (hU k).1 (hU k).2.1 hWithin4 ι hℓ (hr v) (hCombinedZero v) (ℓ v) (hoff v hWitness)).2
      rw [projective_op_congr e1 s, fibre_interp_ramp_points_eq S hW (hU k).1 (hU k).2.1 hWithin4 hℓ N (fun v => a v k) (fun v => b v k) hkx hTailBlockCancels s,
        normOf_box_sq, gram_fibre_interp_eq_zero2 S hW (hU k).1 (hU k).2.1 hWithin4 ι hℓ N hr hCombinedZero hrf hoff _ _ _ s, ih,
        norm_sq_point_eq_table_gram S (DisjointWindowProfiles.affine_window_profile_decreasing hW (hU k).1 (hU k).2.1 _ _) ι, Finset.sum_insert hk]
      ring
  have h := key Finset.univ
  have h2 := DisjointWindowProfiles.sum_window_self_pairings_le_bound (r := r) U hUo hdisj N a b
  linarith

end ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
