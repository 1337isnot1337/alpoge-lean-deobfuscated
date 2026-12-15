/- Reading edition
Derives distance and Gram formulas for lifts of degree filtrations and proves closure
under scaling, addition, and approximation in the weighted L² norm.
-/

module

public import P.PrimeCoordinates.G.GrowthActionLiftConditions
public import P.PrimeCoordinates.T.TransportedFamilyGraphGeometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace DegreeFiltration
variable [W.IsDense] {ϱ rhoPrime : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
  {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L)
include hγ hL
theorem degree_smul2 (c : ℝ≥0) : degree4 D η l j (c * ϱ) (c • γ) L = c • degree4 D η l j ϱ γ L := by
  have weight3 := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [degree4, degree4, ← (weighted_digit_sum_linear_and_gram weight3 weight3 c hL).2.1]
  congr 1
  funext i μ
  simp only [transitionWeights, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem degree_add : degree4 D η l j (ϱ + rhoPrime) (γ + γ') L = degree4 D η l j ϱ γ L ⊞₂ degree4 D η l j rhoPrime γ' L := by
  rw [degree4, degree4, degree4, ← (weighted_digit_sum_linear_and_gram (transition_weights_admissible hγ) (transition_weights_admissible hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [transitionWeights, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem dist_degree_sq_eq_integral (h : Orthogonal2 p η l) :
    dist (degree4 D η l j ϱ γ L) (degree4 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p := by
  have m := D.measure_finite_support_mass
  rw [D.measure_eq_canonical (by have := h.hLarge; omega)] at m
  have := m.1
  rw [hγ.integral_sub_sq_eq m.2.1 hγ', dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, gram_transition_digit_sums h hγ hγ hL, gram_transition_digit_sums h hγ' hγ' hL,
    gram_transition_digit_sums h hγ hγ' hL]
  ring
end DegreeFiltration

private theorem integral_sq_sub_eq_zero_of_ae_eq {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_of_dist_sq_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [MetricCone X]
private theorem tendsto_scaled_inner (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => pairing2 (x n) b) atTop (𝓝 (pairing2 a b)) := by
  simpa only [Function.comp_def] using (continuous_inner2.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem tendsto_translated_box_error_zero [CompleteCATZeroSpace X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (continuous_box.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem controlledApprox_of_tendsto {K : Type} [Field K] {M : FiniteRankModel.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, ControlledApprox Ξ (x n) (y n)) : ControlledApprox Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (asymptotic_dist_nonneg _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := asymptotic_dist_triangle Ξ a (x n) b
    have h₂ := asymptotic_dist_triangle Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [asymptotic_dist_le_dist Ξ a (x n), asymptotic_dist_le_dist Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace GrowthActionCompatibility
open SignedCoordinate hiding degree_smul2
open DegreeFiltration
variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : Orthogonal2 p η l) (hG : Good D η l j G)
include h hG
theorem lift_up_zero : O.Lift 1 0 (G.up (j + 1)) where
  weight3 := isAdmissibleWeight.const 0
  symmetric2 := (hG.up_properties h j.le_succ).1
  le := by simpa using (hG.up_properties h j.le_succ).2.2.1
  gramEq L hL := by simpa using gram_up_self h hG hL
  inducedMap := by rw [O.Z.embed_base_eq_zero (by simp), one_smul, box_zero]
  controlled_approx_of_same_point L hL := (hG.prepend_and_up_controlled_approx h hL).2
theorem lift_successor_one : O.Lift 1 1 (prependDigit G) where
  weight3 := isAdmissibleWeight.const 1
  symmetric2 := hG.prepend_digit_symmetric h
  le := by simpa using hG.prepend_digit_le_partition h
  gramEq L hL := by simpa using (hG.prepend_up_gram_and_nonpositive h hL).1
  inducedMap := by rw [O.graph_prepend_digit_eq_growth_add_F h hG (reduceCoeffs_basis_ne_zero 0), reduce_coeffs_basis, one_smul]
  controlled_approx_of_same_point L hL := (hG.prepend_and_up_controlled_approx h hL).1
variable {O} {ϱ rhoPrime : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}
theorem Lift.map_eval_of_reduction_ne_zero (hq : O.Lift ϱ γ q) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    O.inducedMap (q (evenLinearForm a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduceCoeffs a) := by
  obtain ⟨g, rfl⟩ := exists_first_basis_image ha
  have move : ∀ {x : LevelFunction W (j + 1)}, Eqv x → O.T.b.toFiltration3 g (O.inducedMap (x (evenLinearForm (basisVector 0)))) = O.inducedMap (x (evenLinearForm (survives g 0))) :=
    fun hx => by rw [O.T.transfer_equivariant, even_coordinate_action_apply, hx.action_linear_form g (reduceCoeffs_basis_ne_zero 0)]
  rw [← move hq.symmetric2.eqv, hq.inducedMap, ← O.act_filtration_step h hG hq.weight3 g (reduceCoeffs_basis_ne_zero 0), reduce_coeffs_basis, G',  G',
    ← move (O.lift_up_zero h hG).symmetric2.eqv, GroupAction2.toFiltration3, isoTransfer_add, isoTransfer_smul]
  rfl
theorem Lift.single_coordinate_condition (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (i : ℕ) : EventuallyMatchesGrowth G g (Finsupp.single i ϱ) (q (evenLinearForm (survives g i))) :=
  eventualEquality_single_weight h hG g i hq.symmetric2.eqv hq.le hq.gramEq
theorem Lift.inner_eq_integral_mul (hq : O.Lift ϱ γ q) (hq' : O.Lift rhoPrime γ' q') {L} (hL : Uniform2 L) :
    pairing2 (q L) (q' L) = ϱ * rhoPrime * (j * dyadicScale η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  have d := reduce_basis_image_ne_zero (1 : LinearGroup p j) 0
  rw [hq.symmetric2.eqv.inner_eq_integral_mul hq'.symmetric2.eqv (nondegenerate_of_nonzero_reduction d) hL, ← O.graphSubgroup_gram h hG (hq.single_coordinate_condition h hG 1 0).mem_hom_iff_intertwines (hq'.single_coordinate_condition h hG 1 0).mem_hom_iff_intertwines,
    hq.map_eval_of_reduction_ne_zero h hG d, hq'.map_eval_of_reduction_ne_zero h hG d,
    (O.gram_and_box_one_generator h hG (O.transported_isOrtho h hG 1 hq.weight3 d) (O.transported_isOrtho h hG 1 hq'.weight3 d) _ _).1,
    O.Z.gram_F_F_same hq.weight3 hq'.weight3 d, O.extendedGroupLaw h hG]
theorem Lift.dist_eq2 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : Uniform2 L) :
    dist (q L) (q' L) = dist (degree4 D η l j ϱ γ L) (degree4 D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, ← inner_self, ← inner_self,
    hq.inner_eq_integral_mul h hG hq hL, hq'.inner_eq_integral_mul h hG hq' hL, hq.inner_eq_integral_mul h hG hq' hL, gram_transition_digit_sums h hq.weight3 hq.weight3 hL,
    gram_transition_digit_sums h hq'.weight3 hq'.weight3 hL, gram_transition_digit_sums h hq.weight3 hq'.weight3 hL]
theorem Lift.unique2 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[logMeasure p] γ') {L} (hL : Uniform2 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.dist_eq2 h hG hq' hL, ← sq_eq_zero_iff, dist_degree_sq_eq_integral hq.weight3 hq'.weight3 hL h,
    integral_sq_sub_eq_zero_of_ae_eq e]
theorem Lift.scaleParameter (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : Uniform2 L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : SampleDomain → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.symmetric2.eqv.comp (uniform_fibers_equiv _)
  have d := reduce_basis_image_ne_zero (1 : LinearGroup p j) 0
  obtain ⟨σ, rfl⟩ := (nondegenerate_of_nonzero_reduction d).conj hL
  refine (eqv σ _ (nondegenerate_of_nonzero_reduction d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.symmetric2.eqv σ _ (nondegenerate_of_nonzero_reduction d)))
  have hβ : slotCompression p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (isUnit_iff_digit_zero_ne_zero _).1 β.isUnit
  have d' : reduceCoeffs ((β : ZMod (p ^ (j + 1))) • survives (1 : LinearGroup p j) 0) ≠ 0 := by
    rw [reduce_coeffs_smul]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := exists_first_basis_image d'
  have form : evenLinearForm (survives g 0) = β.mulLeft ∘ evenLinearForm (survives 1 0) := by rw [hg]; exact linear_form_smul _ _ _
  have theta : signedCoordinateSum W evenEmbedding g (Finsupp.single 0 (ϱ : ℝ)) = signedCoordinateSum W evenEmbedding (1 : LinearGroup p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [weighted_boxSum_single_zero, weighted_boxSum_single_zero, form]
    exact congrArg _ (partitionElement_eq_of_refines (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (survives g 0) = O.G' (survives 1 0) := by
    rw [G', form]
    exact congrArg O.inducedMap ((hG.up_properties h j.le_succ).2.2.2.1 β _ (nondegenerate_of_nonzero_reduction d))
  beta_reduce
  rw [← form]
  refine O.graphSubgroup_injective h hG ((hq.single_coordinate_condition h hG g 0).congr h hG theta).mem_hom_iff_intertwines (hq.single_coordinate_condition h hG 1 0).mem_hom_iff_intertwines ?_
  rw [hq.map_eval_of_reduction_ne_zero h hG (reduce_basis_image_ne_zero g 0), hq.map_eval_of_reduction_ne_zero h hG d, unit, hg, reduce_coeffs_smul, O.Z.F_smul_digit hq.weight3 hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  weight3 := hq.weight3.smul c
  symmetric2 := ⟨hq.symmetric2.eqv.smul c, fun E hE => (hq.symmetric2.outputNode E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  gramEq L hL := by rw [inner_smul_left2, hq.gramEq L hL, NNReal.coe_mul, mul_assoc]
  inducedMap := by rw [O.transfer_smul2, hq.inducedMap, smul_box, mul_smul, O.Z.F_smul_weight hq.weight3 c (by simp)]
  controlled_approx_of_same_point L hL := by rw [degree_smul2 hq.weight3 hL, ControlledApprox, asymptotic_dist_smul, hq.controlled_approx_of_same_point L hL, mul_zero]
private theorem Lift.controlledApprox_box (hq : O.Lift ϱ γ q) (hq' : O.Lift rhoPrime γ' q') {L} (hL : Uniform2 L) :
    ControlledApprox (prefixPartitionSum W (j + 1) L) (q L ⊞₂ q' L) (degree4 D η l j (ϱ + rhoPrime) (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.exists_representing_block
  obtain ⟨of_equiv2, -, -, admissibleMultiplicityFamilies, -⟩ := digit_sums_opposite_and_cancel (D := D) hL hB
  rw [degree_add hq.weight3 hq'.weight3 hL]
  exact (gram_le_and_approx_box_of_approx of_equiv2 (admissibleMultiplicityFamilies _ (transition_weights_admissible hq.weight3)) (admissibleMultiplicityFamilies _ (transition_weights_admissible hq'.weight3)) (hq.controlled_approx_of_same_point L hL)
    (hq'.controlled_approx_of_same_point L hL)).2 (by rw [hq.inner_eq_integral_mul h hG hq' hL, ← degree4, ← degree4, gram_transition_digit_sums h hq.weight3 hq'.weight3 hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift rhoPrime γ' q') : O.Lift (ϱ + rhoPrime) (γ + γ') fun E => q E ⊞₂ q' E := by
  have weight3 := hq.weight3.add hq'.weight3
  have eqv := hq.symmetric2.eqv.box hq'.symmetric2.eqv
  have outputNode : ∀ L, Uniform2 L → InFixedPolar (q L ⊞₂ q' L) := fun L hL => by
    simpa using (ControlledApprox.slotCompression hL (by have := h.hLarge; omega) (transition_weights_admissible weight3) (hq.controlledApprox_box h hG hq' hL)).1 0
  have d := reduce_basis_image_ne_zero (1 : LinearGroup p j) 0
  have inducedMap : O.inducedMap (q (evenLinearForm (survives 1 0)) ⊞₂ q' (evenLinearForm (survives 1 0))) =
      (ϱ + rhoPrime) • O.G' (survives 1 0) ⊞₂ O.Z.F (γ + γ') (reduceCoeffs (survives (1 : LinearGroup p j) 0)) := by
    rw [O.graphSubgroup_box h hG (hq.single_coordinate_condition h hG 1 0).mem_hom_iff_intertwines (hq'.single_coordinate_condition h hG 1 0).mem_hom_iff_intertwines, hq.map_eval_of_reduction_ne_zero h hG d, hq'.map_eval_of_reduction_ne_zero h hG d,
      (O.gram_and_box_one_generator h hG (O.transported_isOrtho h hG 1 hq.weight3 d) (O.transported_isOrtho h hG 1 hq'.weight3 d) _ _).2,
      O.Z.F_add_weight hq.weight3 hq'.weight3 d]
  refine ⟨weight3, ⟨eqv, outputNode⟩, fun E E' hE => ?_, fun L hL => ?_, reduce_coeffs_basis (p := p) (j := j) 0 ▸ inducedMap,
    fun L hL => hq.controlledApprox_box h hG hq' hL⟩
  ·
    have split : ∀ L, Uniform2 (pair2 L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + rhoPrime) • partitionValue W E' =
        (q L ⊞₂ ϱ • partitionValue W E') ⊞₂ (q' L ⊞₂ rhoPrime • partitionValue W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, Invariant2 E' (c • partitionValue W E') := fun c => (stabilizer_fixed_closed_subcone E').1.smul c _ (partitionElement_fixedByStabilizer hL.snd.1)
      rw [(indep_product_formulas hL.linear_independent_of_cover (hq.symmetric2.outputNode L hL.toPaired) (hq'.symmetric2.outputNode L hL.toPaired) (outputNode L hL.toPaired) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hL.toPaired)
        (hq'.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hL.toPaired) (fix ϱ) (fix rhoPrime)).2.2, smul_box_smul_same]
    exact (split _ (hE.pair_add_function_of_snd id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.single_coordinate_condition h hG 1 0).box h hG (hq'.single_coordinate_condition h hG 1 0)).mem_hom_iff_intertwines
    have prod := (O.gram_and_box_one_generator h hG (O.transported_isOrtho h hG 1 weight3 d) (O.ortho_set_closed h hG 1).zero (ϱ + rhoPrime) 1).1
    rw [eqv.inner_eq_integral_mul (O.lift_up_zero h hG).symmetric2.eqv (nondegenerate_of_nonzero_reduction d) hL, ← O.graphSubgroup_gram h hG mem (up_matchesGrowth_single h hG 1 0).mem_hom_iff_intertwines, inducedMap]
    simpa using prod
theorem exists_lift_of_l2_tendsto {gammaPrime : ℕ → ℝ → ℝ≥0} {qs : ℕ → LevelFunction W (j + 1)} (hq : ∀ n, O.Lift ϱ (gammaPrime n) (qs n))
    (hγ : isAdmissibleWeight p γ) (e : Tendsto (fun n => ∫ μ, ((gammaPrime n μ : ℝ) - γ μ) ^ 2 ∂logMeasure p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have hTendsto4 : ∀ L, Uniform2 L → Tendsto (fun n => degree4 D η l j ϱ (gammaPrime n) L) atTop (𝓝 (degree4 D η l j ϱ γ L)) :=
    fun L hL => tendsto_of_dist_sq_tendsto_zero e fun n => dist_degree_sq_eq_integral (hq n).weight3 hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : LevelFunction W (j + 1), ∀ L, Uniform2 L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (hTendsto4 L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).dist_eq2 h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).symmetric2.eqv g E hE] using lim _ (hE.rename2 g)
  · exact is_closed_fixed_polar.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).symmetric2.outputNode E hE)
  · refine tendsto_nhds_unique (tendsto_translated_box_error_zero (lim _ (hE.pair_add_function_of_snd id).toPaired) tendsto_const_nhds) ?_
    exact (tendsto_translated_box_error_zero (lim E hE.toPaired) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (tendsto_scaled_inner (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).gramEq L hL).symm
  · refine tendsto_nhds_unique (((lipschitz_toFiltration O.T.inducedMap).continuous.tendsto _).comp (lim _ (nondegenerate_basis 0))) ?_
    refine (tendsto_translated_box_error_zero tendsto_const_nhds (tendsto_of_dist_sq_tendsto_zero e fun n => ?_)).congr fun n => (hq n).inducedMap.symm
    rw [O.Z.dist_sq_F_eq_integral (hq n).weight3 hγ (by simp), O.extendedGroupLaw h hG]
  · exact controlledApprox_of_tendsto (lim L hL) (hTendsto4 L hL) fun n => (hq n).controlled_approx_of_same_point L hL
theorem Lift.mass2 (hq : O.Lift ϱ γ q) {L} (hL : Uniform2 L) :
    pairing2 (partitionValue W L) (q L) = ϱ * (j * dyadicScale η) + ∫ μ, (γ μ : ℝ) ∂logMeasure p := by
  have d := reduce_basis_image_ne_zero (1 : LinearGroup p j) 0
  have up := hG.up_properties h j.le_succ
  have is := expansion_is_generator (1 : LinearGroup p j) 0
  have low : ∀ u ∈ growthMatchingClosure G 1, ϱ * pairing2 u (G.up (j + 1) (evenLinearForm (survives 1 0))) +
      pairing2 (O.inducedMap u) (O.Z.F γ (reduceCoeffs (survives (1 : LinearGroup p j) 0))) ≤ pairing2 u (q (evenLinearForm (survives 1 0))) := fun u hu => by
    rw [← O.graphSubgroup_gram h hG hu (hq.single_coordinate_condition h hG 1 0).mem_hom_iff_intertwines, ← O.graphSubgroup_gram h hG hu (up_matchesGrowth_single h hG 1 0).mem_hom_iff_intertwines, hq.map_eval_of_reduction_ne_zero h hG d,
      ← inner_smul_right2]
    exact inner_box_left_of_compatible _ _ _
  have top := low _ (partition_matchesGrowth_single h hG 1 0).mem_hom_iff_intertwines
  have neg := low _ (weighted_boxSum_single_neg_one (W := W) (1 : LinearGroup p j) 0 ▸ (eventualEquality_weightedSum h hG 1 _).mem_hom_iff_intertwines)
  have of_equiv2 := (coordinateExpansion evenEmbedding (1 : LinearGroup p j) 0).of_equiv2 (W := W)
  have admissibleMultiplicityFamilies := (of_equiv2.compatible_iff_inner_add_eq_zero _).1 (SignedDigitExpansion.cancelsOnSteps_of_on ((up.1.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_of_nonzero_reduction d)).on is.ge))
  have le := of_equiv2.inner_add_inner_nonpos (q (evenLinearForm (survives 1 0)))
  obtain ⟨m₁, m₂⟩ := O.mass2 h hG hq.weight3 1 0 0
  have mG := up.2.2.2.2.1 _ (nondegenerate_of_nonzero_reduction d)
  rw [ite_eq_left rfl, O.extendedGroupLaw h hG] at m₁ m₂
  rw [is.top] at m₁ admissibleMultiplicityFamilies le
  rw [inner_comm (G.up _ _), inner_comm (G.up _ _), mG] at admissibleMultiplicityFamilies
  rw [inner_comm (q _), inner_comm (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right admissibleMultiplicityFamilies] at neg
  rw [partitionElement_equivariant.inner_eq_integral_mul hq.symmetric2.eqv (nondegenerate_of_nonzero_reduction d) hL]
  linarith
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
