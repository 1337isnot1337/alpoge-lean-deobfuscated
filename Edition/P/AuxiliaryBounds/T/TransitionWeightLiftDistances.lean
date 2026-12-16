/- Reading edition
Describes transition weight profiles and their truncation, proves integrability of
admissible weights, and expresses squared distances between lifts as the L² distance of
their weight functions under logarithmic measure.
-/

module

public import P.AuxiliaryBounds.C.CoordinateFormLiftIdentities

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (projected_shift_le_scaled_partition)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ}

theorem transition_weights_apply {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ joinShiftedUnit η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    degreeWeight η l j ϱ γ i μ = if i < j then ϱ * windowWeight η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - windowWeight η l μ) = 0 := by
    by_cases hμ : μ ∈ joinShiftedUnit η l
    · simp [windowWeight, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  have h1 : γ μ * windowWeight η l μ = γ μ := by
    by_cases hμ : μ ∈ joinShiftedUnit η l
    · simp [windowWeight, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  unfold degreeWeight
  split_ifs <;> simp [h0, h1] <;> omega
theorem inf_transition_weights {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ joinShiftedUnit η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ degreeWeight η l j ϱ γ = degreeWeight η l j c ((fun _ => c) ⊓ γ) := by
  have hγ' : ∀ μ ∉ joinShiftedUnit η l, ((fun _ => c) ⊓ γ) μ = 0 := fun μ hμ => by simp [hγ μ hμ]
  funext i μ
  show c ⊓ degreeWeight η l j ϱ γ i μ = degreeWeight η l j c ((fun _ => c) ⊓ γ) i μ
  rw [transition_weights_apply hγ, transition_weights_apply hγ']
  split_ifs
  · by_cases hμ : μ ∈ joinShiftedUnit η l
    · simp [windowWeight, Set.indicator_of_mem hμ, le]
    · simp [windowWeight, Set.indicator_of_notMem hμ]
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
theorem integral_sq_clipped_window_error_le (h : WindowBounds p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • energy η l) μ : ℝ) - (l.toNNReal • windowWeight η l) μ) ^ 2 ∂logMeasure p
      ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.one_le_l]
  have hw : MeasurableSet (joinShiftedUnit η l) := measurableSet_Ioo
  calc _ = ∫ μ in joinShiftedUnit η l, (max (l - ρ * energy η l μ) 0) ^ 2 ∂logMeasure p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ joinShiftedUnit η l
        · simp only [Set.indicator_of_mem hμ, windowWeight, Pi.inf_apply, Pi.smul_apply, smul_eq_mul,
            Pi.one_apply, NNReal.coe_min, NNReal.coe_mul, mul_one, Real.coe_toNNReal _ hl.le]
          rcases le_total l (ρ * energy η l μ) with hle | hle
          · rw [min_eq_left hle, max_eq_right (by linarith)]
            ring
          · rw [min_eq_right hle, max_eq_left (by linarith)]
            ring
        · have hψ : energy η l μ = 0 := by
            by_contra hNonzero
            exact hμ ((h.energy_le_and_pos_iff μ).2.1 (pos_iff_ne_zero.2 hNonzero))
          simp [Set.indicator_of_notMem hμ, windowWeight, hψ]
    _ ≤ _ := h.integral_sq_energy_deficit_le (ρ := ρ) (by exact_mod_cast hρ)
variable [W.IsDense] {D : WeightedSupportData W} {G : DigitFamily W j} {O : GrowthLiftData D η l G} (h : WindowBounds p η l)
  (hG : Good D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : DigitFamily W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem dist_lift_sq_eq_integral_log_measure (hx' : O.Lift ϱ β' x') {L} (hL : Uniform2 L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂logMeasure p := by
  rw [hx.dist_eq2 h hG hx' hL]
  exact LinearCombinations.dist_degree_sq_eq_integral hx.weight3 hx'.weight3 hL h
theorem lift_meet (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ joinShiftedUnit η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (meet2 W c x) := by
  have hp : 3 ≤ p := by have := h.hSevenLeP4; omega
  have hδ : isAdmissibleWeight p ((fun _ => c) ⊓ β) := (isAdmissibleWeight.const c).min hx.weight3.1
  have h0 : Uniform2 (evenForm (basisVector 0 : PrimePowerCoordSpace p j)) := nondegenerate_even_linear_form (reduceCoeffs_basis_ne_zero 0)
  have hm := projected_shift_equivariant hx.symmetric2.eqv c
  set Q := meet2 W c x (evenForm (basisVector 0)) with hQ
  set ξ := c • O.G' (basisVector 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hξ
  have hGramZero : pairing2 (O.G' (basisVector 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero 0)).weight3 hδ).1 _ (by simp)
  have hNormXiSq : norm2 ξ ^ 2 =
      c * c * (j * logWindowWidth η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [normOf_box_sq, inner_smul_left2, hGramZero, normOf_smul, mul_pow, norm_G_basis_vector_sq h hG, ← inner_self,
      O.Z.gram_F_F_same hδ hδ (by simp)]
    ring
  have up := model_integral_le_pow D c (is_admissible_weight_degree_weight hx.weight3) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [transition_weights_apply supp]
      split_ifs
      · by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, hμ]
      · exact hβ μ
      · exact zero_le) hx.symmetric2.eqv hx.controlled_approx_of_same_point nondegenerate_seq_even_linear_form_basis
  rw [inf_transition_weights supp le, ← hQ, ← degree4, ← inner_self (degree4 ..), gram_degree h hδ hδ h0,
    ← O.extendedGroupLaw h hG, ← hNormXiSq] at up
  have lim := (nondegenerate_seq_even_linear_form_basis (p := p) (j := j)).tendsto_frobenius_lift_shifted_partition hx.symmetric2.eqv c
  have mem : ∀ i, shiftedPartition c x (evenForm (basisVector 0)) (evenForm (basisVector (i + 1))) ∈ eventualGramLiftClosure G 1 := fun i =>
    subset_closure ⟨_, shifted_partition_two_coord_weights h hG hx i.succ_ne_zero hc le⟩
  have cone := growth_matching_closure_flat_and_closed h hG (1 : LinearGroup p j)
  have hConeMem := fun N => (uniform_barycenter_properties _ N).2.2.2 _ (cone.1.closed_convex_nonempty cone.2) fun i _ => mem i
  have hQMemCone : Q ∈ eventualGramLiftClosure G 1 := cone.2.mem_of_tendsto lim (.of_forall hConeMem)
  have low : norm2 ξ ^ 2 ≤ pairing2 (O.inducedMap Q) ξ := by
    have lim' : Tendsto (fun N => O.inducedMap (prefixBarycenter (fun i => shiftedPartition c x (evenForm (basisVector 0)) (evenForm (basisVector (i + 1)))) N))
        atTop (𝓝 (O.inducedMap Q)) := tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N => (to_filtration_dist_add_gram h hG O.T (hConeMem N) hQMemCone).1.symm)
    refine ge_of_tendsto' ((continuous_inner2.tendsto (O.inducedMap Q, ξ)).comp
      (lim'.prodMk_nhds tendsto_const_nhds)) fun N => ?_
    rw [Function.comp_apply, GrowthLiftData.inducedMap, to_filtration_frobenius_lift h hG O.T mem]
    refine le_trans ?_ ((uniform_barycenter_properties _ N).1 ξ)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      hNormXiSq.trans_le (model_integral_pos h hG hx i.succ_ne_zero le)
  have hGraphNormEq : norm2 (O.inducedMap Q) = norm2 Q := (Filtration2.inner_le_map_and_norm_map _ _ _ Q 0).2
  have hImageQEqXi : O.inducedMap Q = ξ := eq_of_norm_le_and_sq_le_gram ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1
    (by rw [hGraphNormEq]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up)) low
  have hQRelation : ControlledApprox (prefixPartitionSum W (j + 1) (evenForm (basisVector 0))) Q (degree4 D η l j c ((fun _ => c) ⊓ β) (evenForm (basisVector 0))) := by
    rw [← hGraphNormEq, hImageQEqXi, add_le_iff_nonpos_right] at up
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm up (sq_nonneg _))
  have hCutRelation : ∀ L, Uniform2 L →
      ControlledApprox (prefixPartitionSum W (j + 1) L) (meet2 W c x L) (degree4 D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq h0 hL
    rw [← eqv_prefix_partition_sum _ g _ h0, ← hm g _ h0, degree4, ← (equivariant_polar_weighted_digit_sum (is_admissible_weight_degree_weight hδ)).eqv g _ h0, ControlledApprox,
      asymptotic_dist_smul_renaming]
    exact hQRelation
  have hOAux := O.lift_up h hG
  refine ⟨hδ, ⟨hm, fun L hL => ?_⟩, projected_shift_le_scaled_partition hx.symmetric2.eqv c, fun L hL => ?_, hImageQEqXi, hCutRelation⟩
  · simpa using ((hCutRelation L hL).slotCompression hL hp (is_admissible_weight_degree_weight hδ)).1 0
  · obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq h0 hL
    rw [← hm g _ h0, ← hOAux.symmetric2.eqv g _ h0, inner_smul_smul2]
    refine (to_filtration_dist_add_gram h hG O.T hQMemCone (subset_closure ⟨_, hOAux.eventually_matches_growth_apply h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← GrowthLiftData.inducedMap, hImageQEqXi, inner_comm]
    exact (gram_smul_self_add (O.G' (basisVector 0)) _ c).trans (by rw [hGramZero, norm_G_basis_vector_sq h hG, add_zero])
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
