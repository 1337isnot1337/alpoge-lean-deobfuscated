/- Reading edition
Studies lifts of graded level functions with prescribed weight and scale. It proves lifts
are closed under scaling and box sums, computes their inner products and distances, and
shows lifts persist under L² limits of weights.
-/

module

public import P.PrimeCoordinates.G.GrowthActionLiftConditionsPart3
public import P.PrimeCoordinates.T.TransportedFamilyConeIdentitiesPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace LinearCombinations
variable [W.IsDense] {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
  {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L)
include hγ hL
theorem degree_smul2 (c : ℝ≥0) : degree4 D η l j (c * ϱ) (c • γ) L = c • degree4 D η l j ϱ γ L := by
  have e : transitionWeights η l j (c * ϱ) (c • γ) = c • transitionWeights η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, transitionWeights]; split_ifs <;> simp [mul_add] <;> ring
  rw [degree4, degree4, e]; exact (weighted_digit_sum_linear_and_gram (transition_weights_admissible hγ) (fun _ => isAdmissibleWeight.const 0) c hL).2.1
include hγ'
theorem degree_add : degree4 D η l j (ϱ + secondWeight) (γ + γ') L = degree4 D η l j ϱ γ L ⊞₂ degree4 D η l j secondWeight γ' L := by
  have e : transitionWeights η l j (ϱ + secondWeight) (γ + γ') = transitionWeights η l j ϱ γ + transitionWeights η l j secondWeight γ' := by
    funext i μ; simp only [Pi.add_apply, transitionWeights]; split_ifs <;> simp [add_mul] <;> ring
  rw [degree4, degree4, degree4, e]; exact (weighted_digit_sum_linear_and_gram (transition_weights_admissible hγ) (transition_weights_admissible hγ') 0 hL).1
theorem dist_degree_sq_eq_integral (h : WindowParameterBounds p η l) :
    dist (degree4 D η l j ϱ γ L) (degree4 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p := by
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, gram_transition_digit_sums h hγ hγ hL, gram_transition_digit_sums h hγ' hγ' hL, gram_transition_digit_sums h hγ hγ' hL,
    ← (D.dimension_eq evenEmbedding).trans (D.measure_eq_canonical (by have := h.hScaledBound8; omega)), isAdmissibleWeight.integral_sub_sq_eq
        (D.B evenEmbedding).measure_compl_support_eq_zero hγ hγ']
  ring
end LinearCombinations

private theorem integral_sq_sub_eq_zero_of_ae_eq {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 := by
  exact integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])
section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_of_dist_sq_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist
    (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]; simpa [← hx] using hr.sqrt
variable [MetricCone X]
private theorem tendsto_gram (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => pairing2 (x n) b) atTop (𝓝 (pairing2 a b)) := by
  exact (((MetricCone.continuous_inner2 (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem tendsto_box [CompleteCATZeroSpace X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => MetricCone.dist_box_eq_of_compatible _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem controlledApprox_of_tendsto {K : Type} [Field K] {M : FiniteRankModel.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, ControlledApprox Ξ (x n)
        (y n)) : ControlledApprox Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b))))
    fun n => ?_) (asymptotic_dist_nonneg _ _ _)
  linarith [asymptotic_dist_triangle Ξ a (x n) b, asymptotic_dist_triangle Ξ (x n) (y n) b, asymptotic_dist_le_dist Ξ a (x n), asymptotic_dist_le_dist Ξ
      (y n) b,
    show asymptoticDist Ξ (x n) (y n) = 0 from h n]
end Limits

section Helpers
variable [W.IsDense] {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L)
private theorem single_zero_one_ne_zero : (Finsupp.single 0 1 : CoordSpace p) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
include hL
private theorem inFixedPolar_of_controlledApprox_degree (h : WindowParameterBounds p η l) {ϱ γ} (hγ : isAdmissibleWeight p γ) {x : W.M.F}
    (hx : ControlledApprox (prefixPartitionSum W (j + 1) L) x (degree4 D η l j ϱ γ L)) : InFixedPolar x := by
  have := (ControlledApprox.slotCompression hL (by have := h.hScaledBound8; omega) (transition_weights_admissible hγ) hx).1 0
  rwa [MetricCone.zero_smul', box_zero] at this
end Helpers

namespace GrowthActionCompatibility
open NatPrimes hiding degree_smul2
open LinearCombinations
variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : WindowParameterBounds p η l) (hG : Good D η l j G)
include h hG
theorem lift_up_zero : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨isAdmissibleWeight.const 0, (hG.up_properties h j.le_succ).1, by simpa using (hG.up_properties h j.le_succ).2.2.1,
    fun L hL => by simp [gram_up_self h hG hL], by rw [O.Z.embed_base_eq_zero single_zero_one_ne_zero, box_zero, one_smul],
    fun L hL => (hG.prepend_and_up_controlled_approx h hL).2⟩
theorem lift_successor_one : O.Lift 1 1 (prependDigit G) := by
  exact ⟨isAdmissibleWeight.const 1, hG.prepend_digit_symmetric h, by simpa using hG.prepend_digit_le_partition h,
      fun L hL => by simp [(hG.prepend_up_gram_and_nonpositive h hL).1],
    by rw [O.graph_prepend_digit_eq_growth_add_F h hG (reduceCoeffs_basis_ne_zero 0), reduce_coeffs_basis, one_smul], fun L hL => (hG.prepend_and_up_controlled_approx h hL).1⟩
variable {O} {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}
theorem Lift.map_eval_of_reduction_ne_zero (hq : O.Lift ϱ γ q) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    O.inducedMap (q (evenLinearForm a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduceCoeffs a) := by
  obtain ⟨g, rfl⟩ := exists_first_basis_image ha
  have e := fun {x : LevelFunction W (j + 1)} (hx : Eqv x) => ((O.T.transfer_equivariant g _).trans (congrArg O.T.inducedMap.toFiltration3
    ((even_coordinate_action_apply g _).trans (hx.action_linear_form g (reduceCoeffs_basis_ne_zero 0))))).symm
  exact (e hq.symmetric2.eqv).trans ((congrArg _ hq.inducedMap).trans ((isoTransfer_add _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((isoTransfer_smul _ _ _ _).trans
    (congrArg _ (e (hG.up_properties h j.le_succ).1.eqv).symm))
    (by rw [← reduce_coeffs_basis (j := j) 0]; exact O.act_filtration_step h hG hq.weight3 g (reduceCoeffs_basis_ne_zero 0)))))
theorem Lift.single_coordinate_condition (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (i : ℕ) : EventuallyMatchesGrowth G g (Finsupp.single i ϱ) (q (evenLinearForm
    (survives g i))) := by
  exact eventualEquality_single_weight h hG g i hq.symmetric2.eqv hq.le hq.gram_eq3
private theorem Lift.mem_level_one (hq : O.Lift ϱ γ q) : q (evenLinearForm (basisVector 0)) ∈ growthMatchingClosure G 1 := by
  simpa only [unit_generator_basis_vector] using (hq.single_coordinate_condition h hG 1 0).mem_hom_iff_intertwines
theorem Lift.inner_eq_integral_mul (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') {L} (hL : Uniform2 L) :
    pairing2 (q L) (q' L) = ϱ * secondWeight * (j * dyadicScale η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  have pl := O.gram_and_box_one_generator h hG (O.transported_isOrtho h hG 1 hq.weight3 single_zero_one_ne_zero) (O.transported_isOrtho h hG 1 hq'.weight3 single_zero_one_ne_zero) ϱ secondWeight
  simp only [unit_generator_basis_vector] at pl
  rw [Eqv.inner_eq_integral_mul hq.symmetric2.eqv hq'.symmetric2.eqv (nondegenerate_basis 0) hL, ← O.graphSubgroup_gram h hG (hq.mem_level_one h hG) (hq'.mem_level_one h hG),
    hq.inducedMap, hq'.inducedMap, pl.1, O.Z.gram_F_F_same hq.weight3 hq'.weight3 single_zero_one_ne_zero, O.extendedGroupLaw h hG]
theorem Lift.dist_eq2 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : Uniform2 L) :
    dist (q L) (q' L) = dist (degree4 D η l j ϱ γ L) (degree4 D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [dist_sq_eq_norm_sq_sub_inner, ← inner_self, hq.inner_eq_integral_mul h hG hq hL, hq'.inner_eq_integral_mul h hG hq' hL,
      hq.inner_eq_integral_mul h hG hq' hL,
    gram_transition_digit_sums h hq.weight3 hq.weight3 hL, gram_transition_digit_sums h hq'.weight3 hq'.weight3 hL, gram_transition_digit_sums h hq.weight3 hq'.weight3 hL]
theorem Lift.unique2 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[logMeasure p] γ') {L}
    (hL : Uniform2 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.dist_eq2 h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    dist_degree_sq_eq_integral hq.weight3 hq'.weight3 hL h, integral_sq_sub_eq_zero_of_ae_eq e]
theorem Lift.scaleParameter (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : Uniform2 L) :
    q (fun ω => β * L ω) = q L := by
  have hd : slotCompression p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [slot_compression_zero_eq_val_cast]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : LevelVector p j := (β : ZMod (p ^ (j + 1))) • basisVector 0 with hLocalEq5
  have ha : reduceCoeffs a ≠ 0 := by rw [hLocalEq5, reduce_coeffs_smul, reduce_coeffs_basis]; exact smul_ne_zero hd single_zero_one_ne_zero
  have fa : evenLinearForm a = fun ω => β * evenLinearForm (basisVector 0 : LevelVector p j) ω := by rw [hLocalEq5]; exact linear_form_smul (ι := evenEmbedding) _ _
  obtain ⟨g, hg⟩ := exists_first_basis_image ha
  have hQMem : q (evenLinearForm a) ∈ growthMatchingClosure G 1 := hg ▸ (EventuallyMatchesGrowth.congr h hG (hq.single_coordinate_condition h hG g 0) (by
    rw [scalar_estimate, scalar_estimate, hg, unit_generator_basis_vector, fa, partitionElement_eq_of_refines (fun _ _ e => congrArg (β.1 * ·) e)
      fun _ _ e => (Units.mul_right_inj β).1 e] : _ = weightedBoxSum W evenEmbedding 1 (Finsupp.single 0 ϱ))).mem_hom_iff_intertwines
  obtain ⟨σ, rfl⟩ := Uniform2.conj (nondegenerate_basis (j := j) 0) hL
  rw [← hq.symmetric2.eqv σ _ (nondegenerate_basis 0), show (fun ω => β.1 * rename2 σ (evenLinearForm (basisVector 0 : LevelVector p j)) ω) = rename2 σ
      (evenLinearForm a) by
    rw [fa]; rfl, ← hq.symmetric2.eqv σ _ (nondegenerate_of_nonzero_reduction ha), O.graphSubgroup_injective h hG hQMem (hq.mem_level_one h hG) (by
    rw [hq.map_eval_of_reduction_ne_zero h hG ha, hq.inducedMap, GrowthActionCompatibility.G', GrowthActionCompatibility.G', fa,
      (hG.up_properties h j.le_succ).2.2.2.1 β _ (nondegenerate_basis 0), hLocalEq5, reduce_coeffs_smul, reduce_coeffs_basis,
          O.Z.F_smul_digit hq.weight3 hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E := by
  exact ⟨hq.weight3.smul c, ⟨hq.symmetric2.eqv.smul c, fun E hE u hu =>
      (inner_smul_left2 c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.symmetric2.outputNode E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL => by rw [inner_smul_left2, hq.gram_eq3 L hL]; push_cast; ring,
    by beta_reduce; rw [O.transfer_smul2 c, hq.inducedMap, smul_box, smul_smul, O.Z.F_smul_weight hq.weight3 c single_zero_one_ne_zero],
    fun L hL => by
      rw [degree_smul2 hq.weight3 hL c]
      exact (asymptotic_dist_smul _ _ _ c).trans (by rw [(hq.controlled_approx_of_same_point L hL : asymptoticDist _ _ _ = 0), mul_zero])⟩
private theorem Lift.controlled_approx_box_add_lifts (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') {L} (hL : Uniform2 L) :
    ControlledApprox (prefixPartitionSum W (j + 1) L) (q L ⊞₂ q' L) (degree4 D η l j (ϱ + secondWeight) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.exists_signed_digit_expansion2
  have k := digit_sums_opposite_and_cancel (D := D) hL hB
  rw [degree_add hq.weight3 hq'.weight3 hL]
  exact (gram_le_and_approx_box_of_approx k.1 (k.2.2.2.1 _ (transition_weights_admissible hq.weight3)) (k.2.2.2.1 _
      (transition_weights_admissible hq'.weight3))
    (hq.controlled_approx_of_same_point L hL) (hq'.controlled_approx_of_same_point L hL)).2 ((gram_transition_digit_sums h hq.weight3 hq'.weight3 hL).trans
        (hq.inner_eq_integral_mul h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') : O.Lift (ϱ + secondWeight)
    (γ + γ') fun E => q E ⊞₂ q' E := by
  have hN : ∀ L, Uniform2 L → InFixedPolar (q L ⊞₂ q' L) := fun L hL =>
    inFixedPolar_of_controlledApprox_degree hL h (hq.weight3.add hq'.weight3) (hq.controlled_approx_box_add_lifts h hG hq' hL)
  have pl := O.gram_and_box_one_generator h hG (O.transported_isOrtho h hG 1 hq.weight3 single_zero_one_ne_zero) (O.transported_isOrtho h hG 1 hq'.weight3 single_zero_one_ne_zero) ϱ secondWeight
  simp only [unit_generator_basis_vector] at pl
  refine ⟨hq.weight3.add hq'.weight3, ⟨hq.symmetric2.eqv.box hq'.symmetric2.eqv, hN⟩, fun E E' hE => ?_, fun L hL => ?_,
    ?_, fun L hL => hq.controlled_approx_box_add_lifts h hG hq' hL⟩
  · have hS : Uniform2 (pair2 (fun ω => E ω + E' ω) E') := hE.pair_add_function_of_snd id
    have pr := fun {Z} (hDataZ : Uniform2 (pair2 Z E')) => indep_product_formulas hDataZ.linear_independent_of_cover (hq.symmetric2.outputNode _ hDataZ.toPaired)
      (hq'.symmetric2.outputNode _ hDataZ.toPaired) (hN _ hDataZ.toPaired) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hDataZ.toPaired) (hq'.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hDataZ.toPaired)
      ((partitionElement_equivariant.smul ϱ).perm_apply_eq_of_fixes_torsion hE.snd) ((partitionElement_equivariant.smul secondWeight).perm_apply_eq_of_fixes_torsion hE.snd)
    beta_reduce
    rw [← smul_box_smul_same, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.exists_signed_digit_expansion2
    have k := digit_sums_opposite_and_cancel (D := D) hL hB
    have u := (gram_le_and_approx_box_of_approx k.1 (k.2.2.2.1 _ (transition_weights_admissible (hq.weight3.add hq'.weight3)))
      (k.2.2.2.1 _ (transition_weights_admissible (ϱ := 1) (isAdmissibleWeight.const 0)))
      (hq.controlled_approx_box_add_lifts h hG hq' hL) (hG.prepend_and_up_controlled_approx h hL).2).1.trans_eq
      (gram_transition_digit_sums (γ' := 0) h (hq.weight3.add hq'.weight3) (isAdmissibleWeight.const 0) hL)
    have lo := inner_box_left_of_compatible (G.up (j + 1) L) (q L) (q' L)
    rw [inner_comm (G.up _ L) (q L), inner_comm (G.up _ L) (q' L), inner_comm (G.up _ L), hq.gram_eq3 L hL,
      hq'.gram_eq3 L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.graphSubgroup_box h hG (hq.mem_level_one h hG) (hq'.mem_level_one h hG), hq.inducedMap, hq'.inducedMap, pl.2,
        O.Z.F_add_weight hq.weight3 hq'.weight3 single_zero_one_ne_zero]
theorem exists_lift_of_l2_tendsto {weightSeq : ℕ → ℝ → ℝ≥0} {qs : ℕ → LevelFunction W (j + 1)} (hq : ∀ n, O.Lift ϱ (weightSeq n)
    (qs n))
    (hγ : isAdmissibleWeight p γ) (e : Tendsto (fun n => ∫ μ, ((weightSeq n μ : ℝ) - γ μ) ^ 2 ∂logMeasure p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : Uniform2 L) => tendsto_of_dist_sq_tendsto_zero e fun n => dist_degree_sq_eq_integral (D := D) (ϱ := ϱ)
      (j := j) (hq n).weight3 hγ hL h
  have ql := fun {L} (hL : Uniform2 L) => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn => ((hq m).dist_eq2 h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have hNondegenerateSpec := fun {L} (hL : Uniform2 L) => controlledApprox_of_tendsto (ql hL) (dl hL) fun n => (hq n).controlled_approx_of_same_point _ hL
  refine ⟨fun L => limUnder atTop (qs · L), hγ, ⟨fun g E hE => ?_, fun E hE => inFixedPolar_of_controlledApprox_degree hE h hγ
      (hNondegenerateSpec hE)⟩,
    fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => hNondegenerateSpec hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n => (hq n).symmetric2.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (tendsto_box (ql (hE.pair_add_function_of_snd id).toPaired) tendsto_const_nhds)
      ((tendsto_box (ql hE.toPaired) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (tendsto_gram (ql hL) _)
      (tendsto_const_nhds.congr fun n => ((hq n).gram_eq3 L hL).symm)
  · exact tendsto_nhds_unique (O.T.inducedMap.lipschitz_one_transfer.continuous.tendsto _ |>.comp (ql (nondegenerate_basis 0)))
      ((tendsto_box tendsto_const_nhds (tendsto_of_dist_sq_tendsto_zero e fun n => by
        rw [O.Z.dist_sq_F_eq_integral (hq n).weight3 hγ single_zero_one_ne_zero, O.extendedGroupLaw h hG])).congr fun n => (hq n).inducedMap.symm)
theorem Lift.mass2 (hq : O.Lift ϱ γ q) {L} (hL : Uniform2 L) :
    pairing2 (partitionValue W L) (q L) = ϱ * (j * dyadicScale η) + ∫ μ, (γ μ : ℝ) ∂logMeasure p := by
  have top := (expansion_is_generator (p := p) (j := j) 1 0).top (W := W)
  have hHomIntertwines := (partition_matchesGrowth_single h hG 1 0).mem_hom_iff_intertwines
  have hWeightedSumIntertwines := (eventualEquality_weightedSum h hG 1 (Finsupp.single 0 (-1))).mem_hom_iff_intertwines
  have mG := (up_matchesGrowth_single h hG 1 0).mem_hom_iff_intertwines
  have hZeroZeroEq := O.mass_eq_one h hG hq.weight3 0 0
  rw [weighted_boxSum_single_neg_one] at hWeightedSumIntertwines
  simp only [unit_generator_basis_vector] at top hHomIntertwines mG
  rw [← top] at hHomIntertwines
  have o := O.graphSubgroup_box h hG hWeightedSumIntertwines hHomIntertwines
  rw [neg_box_top] at o
  rw [Eqv.inner_eq_integral_mul partitionElement_equivariant hq.symmetric2.eqv (nondegenerate_basis 0) hL, ← top, ← O.graphSubgroup_gram h hG hHomIntertwines (hq.mem_level_one h hG), hq.inducedMap,
    MetricCone.Orthogonal2.inner_box_of_compatible ((box_comm _ _).trans (o.symm.trans O.T.inducedMap.transfer_zero))
        (MetricCone.Orthogonal2.smul ?_ ϱ) ?_, inner_smul_right2,
    O.graphSubgroup_gram h hG hHomIntertwines mG, hZeroZeroEq.1, if_pos rfl, top, (hG.up_properties h j.le_succ).2.2.2.2.1 _ (nondegenerate_basis 0),
        O.extendedGroupLaw h hG]
  · rw [MetricCone.Orthogonal2, O.graphSubgroup_gram h hG mG hHomIntertwines, O.graphSubgroup_gram h hG mG hWeightedSumIntertwines, add_comm]
    exact orthogonal_of_on (((hG.up_properties h j.le_succ).1.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_basis 0)).on (le_of_eq
        (expansion_is_generator 1 0).symm))
  · rw [MetricCone.Orthogonal2, inner_comm, inner_comm _ (O.inducedMap _), hZeroZeroEq.1, hZeroZeroEq.2, add_neg_cancel]
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
