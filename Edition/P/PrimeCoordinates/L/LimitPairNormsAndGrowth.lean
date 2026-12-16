/- Reading edition
Defines limitPair and targetTransitionPair with equal squared norms under WindowParams
and Good, proves shear growth matching, and under BranchWeights and SaturatedFiltration
proves a pairing2 lower bound for shiftedPairModel and a Cauchy barycenter limit.
-/

module

public import P.PrimeCoordinates.P.PencilBaseSaturation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem gram_lower_bound_average (h : ∀ i, c ≤ pairing2 (u i) z) (N : ℕ) : c ≤ pairing2 (prefixBarycenter u N) z := by
  refine le_trans ?_ ((uniform_barycenter_properties u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [CompleteCATZeroSpace X] in
theorem gram_lower_bound_limit (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ pairing2 (u i) z) : c ≤ pairing2 x z :=
  ge_of_tendsto' ((continuous_inner2.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def limitPair (O : GrowthActionCompatibility D η l G) (a b : LevelVector p j) : O.T.N.F :=
  upperThreshold η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (tentWeight η l) (reduceCoeffs a)
def targetTransitionPair (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) : W.M.F :=
  transitionDigitSum D η l j (upperThreshold η l) (tentWeight η l) (inputCoord p j 0) ⊞₂ transitionDigitSum D η l j (upperThreshold η l) 0 (inputCoord p j 1)

theorem gram_le_gram_graph_map (O : GrowthActionCompatibility D η l G) (u u' : W.M.F) : pairing2 u u' ≤ pairing2 (O.inducedMap u) (O.inducedMap u') :=
  (Filtration2.inner_le_map_and_norm_map _ _ _ u u').1
theorem norm_graph_map (O : GrowthActionCompatibility D η l G) (u : W.M.F) : norm2 (O.inducedMap u) = norm2 u := (Filtration2.inner_le_map_and_norm_map _ _ _ u u).2

variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : WindowParams p η l) (hG : Good D η l j G)
include h hG
theorem symmetric_up : EquivariantPolarFamily (G.up (j + 1)) := (hG.up_properties h j.le_succ).1
theorem generator_pair_eq_graph_basis {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisVector a) ⊞₂ O.G' (basisVector b) = O.inducedMap (G.up (j + 1) (inputCoord p j a) ⊞₂ G.up (j + 1) (inputCoord p j b)) :=
  (generator_pair_eq_graph O h hG 1 hab).trans (by rw [transformedGrowthSum, finsetBoxSum_pair hab]; rfl)
theorem cancelled_generator_pair {a b : LevelVector p j} (ha : reduceCoeffs a ≠ 0) (hb : reduceCoeffs b ≠ 0) : O.Z.isCancelledAll (O.G' a ⊞₂ O.G' b) :=
  O.Z.isFibreClosedCone_cancelled.cone.box _ (O.cancelled_growth_of_reduce_ne_zero h hG ha) _ (O.cancelled_growth_of_reduce_ne_zero h hG hb)
theorem norm_up_sq {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) : norm2 (G.up (j + 1) L) ^ 2 = j * windowLogWidth η :=
  hG.norm_sq_eq_level_mul_windowLogWidth h (hL.comp (balanced_reduce j.le_succ))
theorem gram_up_eq_zero_of_nondegenerate {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L')) :
    pairing2 (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := uniform_pair_iff.1 hL
  gram_eq_zero_of_indep i ((symmetric_up h hG).inFixedPolar L u) ((symmetric_up h hG).eqv.invariant_of_uniform u) ((symmetric_up h hG).eqv.invariant_of_uniform u')
theorem norm_generator_pair_sq : norm2 (O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1)) ^ 2 = 2 * (j * windowLogWidth η) := by
  rw [generator_pair_eq_graph_basis O h hG zero_ne_one, norm_graph_map, normOf_box_sq, norm_up_sq h hG (generalPosition_inputCoord 0).uniform, norm_up_sq h hG (generalPosition_inputCoord 1).uniform,
    gram_up_eq_zero_of_nondegenerate h hG (generalPosition_pair zero_ne_one).uniform]
  ring
theorem norm_limitPair_sq : norm2 (limitPair O (basisVector 0) (basisVector 1)) ^ 2 =
    upperThreshold η l ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (tentWeight η l μ * tentWeight η l μ : ℝ) ∂logMeasure p := by
  rw [limitPair, normOf_box_sq, normOf_smul, mul_pow, norm_generator_pair_sq O h hG, ← inner_self (O.Z.F _ _),
    O.Z.gram_F_F_same (tentWeight_admissible η l) (tentWeight_admissible η l) (reduceCoeffs_basis_ne_zero 0), O.measure_eq_logMeasure h hG, inner_smul_left2,
    ((cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1)).pairings_eq_zero_and_cancels (tentWeight_admissible η l)).1 _ (reduceCoeffs_basis_ne_zero 0)]
  ring
omit hG in
theorem norm_targetTransitionPair_sq : norm2 (targetTransitionPair D η l j) ^ 2 =
    upperThreshold η l ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (tentWeight η l μ * tentWeight η l μ : ℝ) ∂logMeasure p := by
  have zero : isAdmissibleWeight p 0 := isAdmissibleWeight.const 0
  rw [← inner_self, targetTransitionPair, transitionDigitSum, transitionDigitSum, (weighted_digit_sum_add_split D (transition_weights_admissible (tentWeight_admissible η l)) (transition_weights_admissible zero)
    (transition_weights_admissible (tentWeight_admissible η l)) (transition_weights_admissible zero) (generalPosition_pair zero_ne_one).uniform).2, ← transitionDigitSum, ← transitionDigitSum,
    gram_transition_digit_sums h (tentWeight_admissible η l) (tentWeight_admissible η l) (generalPosition_inputCoord 0).uniform, gram_transition_digit_sums h zero zero (generalPosition_inputCoord 1).uniform]
  simp
  ring

theorem matches_growth_single_neg (g : LinearGroup p j) (a : ℕ) : EventuallyMatchesGrowth G g (Finsupp.single a (-1)) ((coordinateExpansion evenEmbedding g a).neg2 W) := by
  have := eventualEquality_weightedSum h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [signedCoordinateSum_single_neg, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem subFamily_shear_eq_one (i : ℕ) : SubFamily (shearToBase p j i) {0, 1} = SubFamily 1 {0, 1} :=
  subFamily_pair_eq_of_basisImage ((basisImage_shearToBase i).2.2 0 (by omega) (by omega)) ((basisImage_shearToBase i).2.2 1 (by omega) (by omega))
theorem matches_growth_shear (i : ℕ) : EventuallyMatchesGrowth G (shearToBase p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (coordinatePairCorrection W j (2 * i + 2) (2 * i + 3)) := by
  rw [← pairExpansion_shear_neg, pairExpansion_neg_eq_box _ zero_ne_one]
  exact (matches_growth_single_neg h hG _ 0).box h hG (matches_growth_single_neg h hG _ 1)

variable {O} {leftWeight2 rightWeight3 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem matches_growth_rescaled (hu : EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (branchWeightThreshold p l)) u) (i : ℕ) :
    EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (upperThreshold η l)) (shiftedPairModel j (doubleLowerThreshold η l) u i) := by
  refine matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i) ?_
  have e : indicatorWeight3 {0, 1} (upperThreshold η l) = indicatorWeight3 {0, 1} (branchWeightThreshold p l) +
      (doubleLowerThreshold η l : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [indicatorWeight_pair zero_ne_one, indicatorWeight_pair zero_ne_one, threePointTotalThreshold_eq_upper_add_lower h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i).symm hu).box h hG ((matches_growth_shear h hG i).smul h hG (doubleLowerThreshold η l))

theorem shiftedPairModel_pairing_ge_norm_sq (hb : BranchWeights p η l leftWeight2 rightWeight3) (hS : MeasurableSet S) (hA : scaleWindow η l ⊆ S)
    (hu : SaturatedFiltration O (branchWeightThreshold p l) (S.indicator leftWeight2) (S.indicator rightWeight3) u) (i : ℕ) :
    norm2 (limitPair O (basisVector 0) (basisVector 1)) ^ 2 ≤ pairing2 (O.inducedMap (shiftedPairModel j (doubleLowerThreshold η l) u i)) (limitPair O (basisVector 0) (basisVector 1)) := by
  have hψ := tentWeight_admissible (p := p) η l
  have g₀ := generalPosition_pair (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := uniform_pair_iff.1 g₀.uniform
  have hBasisPair := cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1)
  set V := O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1) with hV
  set ψ := O.Z.F (tentWeight η l) (reduceCoeffs (basisVector 0 : LevelVector p j)) with hPsiDef
  set n := coordinatePairCorrection W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * windowLogWidth η)) ≤ pairing2 (O.inducedMap n) V := by
    rw [hV, generator_pair_eq_graph_basis O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (gram_le_gram_graph_map O _ _)
    have f₀ := (symmetric_up h hG).eqv.invariant_of_uniform u₀
    have f₁ := (symmetric_up h hG).eqv.invariant_of_uniform u₁
    have par : _ + _ = _ := orthogonal_top_neg (W := W) (on_of_fixed (pairExpansion_shear_is_input i) (fixed_box_of_eqv (symmetric_up h hG).eqv (symmetric_up h hG).eqv g₀.uniform))
    rw [pairExpansion_shear_neg, (pairExpansion_shear_is_input i).top, inner_comm, gram_box_add g₀.uniform (f₀.mono (fst_factors_through_pair _ _)) (f₁.mono (snd_factors_through_pair _ _)),
      (partitionElement_pair_of_indep ind).1, gram_box_indep ind (polar_partitionElement u₀.1) (partitionElement_fixedByStabilizer u₀.1) (partitionElement_fixedByStabilizer u₁.1) f₁, box_comm,
      gram_box_indep ind.symm (polar_partitionElement u₁.1) (partitionElement_fixedByStabilizer u₁.1) (partitionElement_fixedByStabilizer u₀.1) f₀, (hG.up_properties h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.up_properties h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [inner_comm]
    linarith
  have n₂ : -∫ μ, (tentWeight η l μ : ℝ) ∂logMeasure p ≤ pairing2 (O.inducedMap n) ψ := by
    have m₀ := (O.gram_inducedMap_coordinate h hG hψ (shearToBase p j i) 0 0).2
    have m₁ := (O.gram_inducedMap_coordinate h hG hψ (shearToBase p j i) 1 0).2
    rw [(basisImage_shearToBase i).2.2 0 (by omega) (by omega), O.measure_eq_logMeasure h hG] at m₀ m₁
    rw [hn, ← pairExpansion_shear_neg, pairExpansion_neg_eq_box _ zero_ne_one, GrowthActionCompatibility.inducedMap,
      (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (matches_growth_single_neg h hG _ 0)) (mem_growth_closure_of_matches (matches_growth_single_neg h hG _ 1))).2.1, inner_comm]
    refine le_trans (le_of_eq ?_) (inner_add_le_inner_box _ _ _)
    rw [inner_comm, inner_comm ψ, m₀, m₁]
    simp
  have c₁ : branchWeightThreshold p l * (2 * (j * windowLogWidth η)) ≤ pairing2 V (O.inducedMap u) := by
    rw [hu.inducedMap]
    refine le_trans ?_ ((add_le_add le_rfl (inner_add_le_inner_box _ _ _)).trans (inner_add_le_inner_box _ _ _))
    rw [inner_smul_right2, inner_self, norm_generator_pair_sq O h hG, (hBasisPair.pairings_eq_zero_and_cancels (hb.hp.indicator3 hS)).1 _ (by simp),
      (hBasisPair.pairings_eq_zero_and_cancels (hb.hm.indicator3 hS)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (tentWeight η l μ * tentWeight η l μ : ℝ) ∂logMeasure p + doubleLowerThreshold η l * ∫ μ, (tentWeight η l μ : ℝ) ∂logMeasure p ≤ pairing2 ψ (O.inducedMap u) := by
    rw [hu.inducedMap]
    refine le_trans ?_ ((add_le_add le_rfl (inner_add_le_inner_box _ _ _)).trans (inner_add_le_inner_box _ _ _))
    have hd : (Finsupp.single 0 1 : CoordSpace p) ≠ 0 := by simp
    have hθ : isAdmissibleWeight p fun _ => doubleLowerThreshold η l := isAdmissibleWeight.const _
    have add := inner_add_le_inner_box (O.Z.F (tentWeight η l) (Finsupp.single 0 1)) (O.Z.F (tentWeight η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => doubleLowerThreshold η l) (Finsupp.single 0 1))
    rw [← O.Z.F_add_weight hψ hθ hd, O.Z.gram_F_F_same hψ hψ hd, O.Z.gram_F_F_same hψ hθ hd, O.Z.gram_F_F_same hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [inner_smul_right2, inner_comm, hPsiDef, (hBasisPair.pairings_eq_zero_and_cancels hψ).1 _ (reduceCoeffs_basis_ne_zero 0), reduce_coeffs_basis,
      O.Z.gram_F_F_same hψ (hb.hp.indicator3 hS) hd, O.Z.gram_F_F_indep hψ (hb.hm.indicator3 hS) (linear_independent_basis_pair zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.measure_eq_logMeasure h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.measure_compl_support_eq_zero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.indicator_tentWeight_mul h hA hμ]
  rw [shiftedPairModel, GrowthActionCompatibility.inducedMap, (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i).symm hu.matches_pair_growth))
    (mem_growth_closure_of_matches ((matches_growth_shear h hG i).smul h hG (doubleLowerThreshold η l)))).2.1, O.T.transfer_smul2, norm_limitPair_sq O h hG, inner_comm]
  refine le_trans ?_ (inner_add_le_inner_box _ _ _)
  have b₁ := inner_add_le_inner_box (O.inducedMap u) (upperThreshold η l • V) ψ
  have b₂ := inner_add_le_inner_box (O.inducedMap n) (upperThreshold η l • V) ψ
  rw [inner_smul_right2] at b₁ b₂
  rw [inner_smul_right2, limitPair, ← hV, ← hPsiDef, inner_comm _ (O.inducedMap u), inner_comm _ (O.inducedMap n)]
  rw [inner_comm] at c₁ c₂
  rw [threePointTotalThreshold_eq_upper_add_lower h, NNReal.coe_add] at c₁
  have r := (upperThreshold η l).coe_nonneg
  have t := (doubleLowerThreshold η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure IsShiftedPairLimit (O : GrowthActionCompatibility D η l G) (u Φ : W.M.F) : Prop where
  mem_closedLevelSet : Φ ∈ closedLevelSet G 1 {0, 1} (upperThreshold η l)
  inducedMap : O.inducedMap Φ = limitPair O (basisVector 0) (basisVector 1)
  on : SupportedOn (pairIndexSet p j 0 1) Φ
  controlledApprox : ControlledApprox (basePairPrefixSum W j) Φ (targetTransitionPair D η l j)
  cut : Invariant2 (digitCoordPair p j 0 1) Φ → cut2 W (doubleLowerThreshold η l) u = Φ

theorem exists_limit_of_cauchy (hb : BranchWeights p η l leftWeight2 rightWeight3) (hS : MeasurableSet S) (hA : scaleWindow η l ⊆ S)
    (hu : SaturatedFiltration O (branchWeightThreshold p l) (S.indicator leftWeight2) (S.indicator rightWeight3) u) : ∃ Φ, IsShiftedPairLimit O u Φ := by
  have hp : 3 ≤ p := by linarith [h.seven_le_p]
  have hTransAdm := fun {a} (ha : isAdmissibleWeight p a) => transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := branchWeightThreshold p l) ha
  obtain ⟨C, up⟩ := shiftedPairModel_barycenter_bound D hp (hTransAdm (hb.hp.indicator3 hS)) (hTransAdm (hb.hm.indicator3 hS)) (doubleLowerThreshold η l) hu.fix hu.degree_sum_approx
    (ξ := targetTransitionPair D η l j) (by
      rw [targetTransitionPair, transitionDigitSum, transitionDigitSum]
      congr 1
      · exact weighted_digit_sum_congr D (transition_weights_admissible (tentWeight_admissible η l))
          (fun i => (hTransAdm (hb.hp.indicator3 hS) i).sub2 measurable_const)
          (fun i hi μ hμ => (hb.transitionWeights_sub_lower h hA hi hμ).1.symm) (generalPosition_inputCoord 0).uniform
      · exact weighted_digit_sum_congr D (transition_weights_admissible (isAdmissibleWeight.const 0))
          (fun i => (hTransAdm (hb.hm.indicator3 hS) i).sub2 measurable_const)
          (fun i hi μ hμ => (hb.transitionWeights_sub_lower h hA hi hμ).2.symm) (generalPosition_inputCoord 1).uniform)
  set combined := limitPair O (basisVector 0) (basisVector 1)
  set β : ℕ → ℕ → W.M.F := fun m N => prefixBarycenter (fun i => shiftedPairModel j (doubleLowerThreshold η l) u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have hBarycenterGrowth : ∀ m N, EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (upperThreshold η l)) (β m N) := fun m N =>
    EventuallyMatchesGrowth.average2 h hG (fun i => matches_growth_rescaled h hG hu.matches_pair_growth (m + i)) N
  have low : ∀ m N, norm2 combined ^ 2 ≤ pairing2 (O.inducedMap (β m N)) combined := fun m N => by
    rw [hβ, GrowthActionCompatibility.inducedMap, map_finite_average h hG O.T fun i => mem_growth_closure_of_matches (matches_growth_rescaled h hG hu.matches_pair_growth (m + i))]
    exact gram_lower_bound_average (fun i => shiftedPairModel_pairing_ge_norm_sq h hG hb hS hA hu (m + i)) N
  have hDistSqAddSqLe : ∀ m N, dist (O.inducedMap (β m N)) combined ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [norm_targetTransitionPair_sq h, ← norm_limitPair_sq O h hG] at this
    rw [dist_sq_eq_norm_sq_sub_inner, norm_graph_map]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have hGraphTendsto : ∀ m, Tendsto (fun N => O.inducedMap (β m N)) atTop (𝓝 combined) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [hDistSqAddSqLe m N])) ε)
  have iso : ∀ {x y}, x ∈ growthMatchingClosure G 1 → y ∈ growthMatchingClosure G 1 → dist (O.inducedMap x) (O.inducedMap y) = dist x y := fun hx hy =>
    (map_preserves_cone_geometry h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (hGraphTendsto 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (mem_growth_closure_of_matches (hBarycenterGrowth 0 _)) (mem_growth_closure_of_matches (hBarycenterGrowth 0 _))] using this
  have hMemClosedLevelSet : Φ ∈ closedLevelSet G 1 {0, 1} (upperThreshold η l) := mem_closure_of_tendsto lim (Eventually.of_forall (hBarycenterGrowth 0))
  have inducedMap : O.inducedMap Φ = combined := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (hGraphTendsto 0)
    simpa only [iso (mem_growth_closure_of_matches (hBarycenterGrowth 0 _)) (closedLevelSet.mem_growth_matching_closure hMemClosedLevelSet)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← inducedMap, iso (mem_growth_closure_of_matches (hBarycenterGrowth m _)) (closedLevelSet.mem_growth_matching_closure hMemClosedLevelSet)] using tendsto_iff_dist_tendsto_zero.1 (hGraphTendsto m))
  have on : SupportedOn (pairIndexSet p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_disjoint_pairIndexSet (p := p) (j := j) I
    refine (fixed_set_closed_subcone {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (uniform_barycenter_properties _ N).2.2.2 _ ((fixed_set_closed_subcone {γ}).1.closed_convex_nonempty (fixed_set_closed_subcone {γ}).2) fun i _ _ e => ?_
    exact e ▸ shifted_pair_model_supported hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, hMemClosedLevelSet, inducedMap, on, le_antisymm ?_ (asymptotic_dist_nonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [hDistSqAddSqLe 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, cut2 W (doubleLowerThreshold η l) u = stabilizerProj (digitCoordPair p j 0 1) (shiftedPairModel j (doubleLowerThreshold η l) u i) := fun i => by
      rw [weight_cut_eq_stabilizerProj (pairExpansion_shear_is_input i) hu.fix, pairExpansion_shear_neg, shiftedPairModel]
    have cone := stabilizer_fixed_closed_subcone (X := W.M.F) (digitCoordPair p j 0 1)
    have h₁ : norm2 (cut2 W (doubleLowerThreshold η l) u) ^ 2 ≤ pairing2 Φ (cut2 W (doubleLowerThreshold η l) u) :=
      gram_lower_bound_limit lim fun N => gram_lower_bound_average (fun i => by rw [pr (0 + i)]; exact (subcone_projection_estimates cone.1 cone.2 _).2.1.ge) N
    have h₂ := (subcone_projection_estimates cone.1 cone.2 (shiftedPairModel j (doubleLowerThreshold η l) u 0)).2.2.2.2 Φ fix
    have h₃ := shiftedPairModel_pairing_ge_norm_sq h hG hb hS hA hu 0
    rw [← stabilizerProj, ← pr 0] at h₂
    rw [show limitPair O (basisVector 0) (basisVector 1) = O.inducedMap Φ from inducedMap.symm, norm_graph_map,
      (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (matches_growth_rescaled h hG hu.matches_pair_growth 0)) (closedLevelSet.mem_growth_matching_closure hMemClosedLevelSet)).2.2] at h₃
    have h₄ := dist_sq_eq_norm_sq_sub_inner Φ (cut2 W (doubleLowerThreshold η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
