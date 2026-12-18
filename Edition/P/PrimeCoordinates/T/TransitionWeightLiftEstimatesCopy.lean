/- Reading edition
Gives explicit transition weights for supported profiles and their meet with constants.
Shows admissible weights are integrable, bounds a clipped energy error by l²/ρ, and writes
squared lift distances as integrals against a logarithmic measure.
-/

module

public import P.PrimeCoordinates.A.AuxiliaryGeneratorGramBoundsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ}

theorem transitionWeights_apply_of_supported {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ joinShiftedUnit η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    transitionWeights η l j ϱ γ i μ = if i < j then ϱ * windowIndicator η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - windowIndicator η l μ) = 0 := by
    by_cases hμ : μ ∈ joinShiftedUnit η l
    · simp [windowIndicator, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  have h1 : γ μ * windowIndicator η l μ = γ μ := by
    by_cases hμ : μ ∈ joinShiftedUnit η l
    · simp [windowIndicator, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  unfold transitionWeights
  split_ifs <;> simp [h0, h1] <;> omega
theorem inf_transitionWeights_of_supported {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ joinShiftedUnit η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ transitionWeights η l j ϱ γ = transitionWeights η l j c ((fun _ => c) ⊓ γ) := by
  have hγ' : ∀ μ ∉ joinShiftedUnit η l, ((fun _ => c) ⊓ γ) μ = 0 := fun μ hμ => by simp [hγ μ hμ]
  funext i μ
  show c ⊓ transitionWeights η l j ϱ γ i μ = transitionWeights η l j c ((fun _ => c) ⊓ γ) i μ
  rw [transitionWeights_apply_of_supported hγ, transitionWeights_apply_of_supported hγ']
  split_ifs
  · by_cases hμ : μ ∈ joinShiftedUnit η l
    · simp [windowIndicator, Set.indicator_of_mem hμ, le]
    · simp [windowIndicator, Set.indicator_of_notMem hμ]
  · rfl
  · simp
omit [Fact p.Prime] in
theorem integrable_coe_weight {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩
theorem integral_sq_clipped_energy_error_le (h : WindowParameterBounds p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • energy η l) μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 ∂logMeasure p
      ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.routing_lower_bound]
  have hw : MeasurableSet (joinShiftedUnit η l) := measurableSet_Ioo
  calc _ = ∫ μ in joinShiftedUnit η l, (max (l - ρ * energy η l μ) 0) ^ 2 ∂logMeasure p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ joinShiftedUnit η l
        · simp only [Set.indicator_of_mem hμ, windowIndicator, Pi.inf_apply, Pi.smul_apply, smul_eq_mul,
            Pi.one_apply, NNReal.coe_min, NNReal.coe_mul, mul_one, Real.coe_toNNReal _ hl.le]
          rcases le_total l (ρ * energy η l μ) with hle | hle
          · rw [min_eq_left hle, max_eq_right (by linarith)]
            ring
          · rw [min_eq_right hle, max_eq_left (by linarith)]
            ring
        · have hψ : energy η l μ = 0 := by
            by_contra hNonzero
            exact hμ ((h.energy_bound_and_pos_iff μ).2.1 (pos_iff_ne_zero.2 hNonzero))
          simp [Set.indicator_of_notMem hμ, windowIndicator, hψ]
    _ ≤ _ := h.integral_energy_residual_sq_le (ρ := ρ) (by exact_mod_cast hρ)
variable [W.IsDense] {D : WeightedSupportSystem W} {G : LevelFunction W j} {O : GrowthActionCompatibility D η l G} (h : WindowParameterBounds p η l)
  (hG : Good D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : LevelFunction W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem dist_sq_lifts_eq_integral (hx' : O.Lift ϱ β' x') {L} (hL : Uniform2 L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂logMeasure p := by
  rw [hx.dist_eq2 h hG hx' hL]
  exact LinearCombinations.dist_degree_sq_eq_integral hx.weight3 hx'.weight3 hL h
theorem lift_inf_const_of_supported (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ joinShiftedUnit η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (meet2 W c x) := by
  have hp : 3 ≤ p := by have := h.hScaledBound8; omega
  have hδ : isAdmissibleWeight p ((fun _ => c) ⊓ β) := (isAdmissibleWeight.const c).min hx.weight3.1
  have h0 : Uniform2 (evenLinearForm (basisVector 0 : LevelVector p j)) := nondegenerate_of_nonzero_reduction (reduceCoeffs_basis_ne_zero 0)
  have hm := projected_shift_equivariant hx.symmetric2.eqv c
  set Q := meet2 W c x (evenLinearForm (basisVector 0)) with hQ
  set ξ := c • O.G' (basisVector 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hξ
  have hGramZero : pairing2 (O.G' (basisVector 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero 0)).weight3 hδ).1 _ (by simp)
  have hNormXiSq : norm2 ξ ^ 2 =
      c * c * (j * dyadicScale η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [normOf_box_sq, inner_smul_left2, hGramZero, normOf_smul, mul_pow, norm_sq_basis_growth_eq_variance h hG, ← inner_self,
      O.Z.gram_F_F_same hδ hδ (by simp)]
    ring
  have up := model_integral_le_pow D c (transition_weights_admissible hx.weight3) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [transitionWeights_apply_of_supported supp]
      split_ifs
      · by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, hμ]
      · exact hβ μ
      · exact zero_le) hx.symmetric2.eqv hx.controlled_approx_of_same_point nondegenerate_basis_form_sequence
  rw [inf_transitionWeights_of_supported supp le, ← hQ, ← degree4, ← inner_self (degree4 ..), gram_transition_digit_sums h hδ hδ h0,
    ← O.extendedGroupLaw h hG, ← hNormXiSq] at up
  have lim := (nondegenerate_basis_form_sequence (p := p) (j := j)).tendsto_barycenter_shiftedPair hx.symmetric2.eqv c
  have mem : ∀ i, boxWithWeightedPartition c x (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector (i + 1))) ∈ growthMatchingClosure G 1 := fun i =>
    subset_closure ⟨_, eventuallyMatchesGrowth_shiftedPair h hG hx i.succ_ne_zero hc le⟩
  have cone := isSubcone_and_isClosed h hG (1 : LinearGroup p j)
  have hConeMem := fun N => (uniform_barycenter_properties _ N).2.2.2 _ (cone.1.closed_convex_nonempty cone.2) fun i _ => mem i
  have hQMemCone : Q ∈ growthMatchingClosure G 1 := cone.2.mem_of_tendsto lim (.of_forall hConeMem)
  have low : norm2 ξ ^ 2 ≤ pairing2 (O.inducedMap Q) ξ := by
    have lim' : Tendsto (fun N => O.inducedMap (prefixBarycenter (fun i => boxWithWeightedPartition c x (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector (i + 1)))) N))
        atTop (𝓝 (O.inducedMap Q)) := tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N => (map_preserves_cone_geometry h hG O.T (hConeMem N) hQMemCone).1.symm)
    refine ge_of_tendsto' ((continuous_inner2.tendsto (O.inducedMap Q, ξ)).comp
      (lim'.prodMk_nhds tendsto_const_nhds)) fun N => ?_
    rw [Function.comp_apply, GrowthActionCompatibility.inducedMap, map_finite_average h hG O.T mem]
    refine le_trans ?_ ((uniform_barycenter_properties _ N).1 ξ)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      hNormXiSq.trans_le (model_integral_pos h hG hx i.succ_ne_zero le)
  have hGraphNormEq : norm2 (O.inducedMap Q) = norm2 Q := (Filtration2.inner_le_map_and_norm_map _ _ _ Q 0).2
  have hImageQEqXi : O.inducedMap Q = ξ := eq_of_norm_le_and_sq_le_gram ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1
    (by rw [hGraphNormEq]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up)) low
  have hQRelation : ControlledApprox (prefixPartitionSum W (j + 1) (evenLinearForm (basisVector 0))) Q (degree4 D η l j c ((fun _ => c) ⊓ β) (evenLinearForm (basisVector 0))) := by
    rw [← hGraphNormEq, hImageQEqXi, add_le_iff_nonpos_right] at up
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm up (sq_nonneg _))
  have hCutRelation : ∀ L, Uniform2 L →
      ControlledApprox (prefixPartitionSum W (j + 1) L) (meet2 W c x L) (degree4 D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq h0 hL
    rw [← prefix_partition_sum_equivariant _ g _ h0, ← hm g _ h0, degree4, ← (weighted_digit_sum_symmetric (transition_weights_admissible hδ)).eqv g _ h0, ControlledApprox,
      asymptoticDist_rename]
    exact hQRelation
  have hOAux := O.lift_up_zero h hG
  refine ⟨hδ, ⟨hm, fun L hL => ?_⟩, projected_shift_le_scaled_partition hx.symmetric2.eqv c, fun L hL => ?_, hImageQEqXi, hCutRelation⟩
  · simpa using ((hCutRelation L hL).slotCompression hL hp (transition_weights_admissible hδ)).1 0
  · obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq h0 hL
    rw [← hm g _ h0, ← hOAux.symmetric2.eqv g _ h0, inner_smul_smul2]
    refine (map_preserves_cone_geometry h hG O.T hQMemCone (subset_closure ⟨_, hOAux.single_coordinate_condition h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← GrowthActionCompatibility.inducedMap, hImageQEqXi, inner_comm]
    exact (gram_smul_self_box_add (O.G' (basisVector 0)) _ c).trans (by rw [hGramZero, norm_sq_basis_growth_eq_variance h hG, add_zero])
end AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
