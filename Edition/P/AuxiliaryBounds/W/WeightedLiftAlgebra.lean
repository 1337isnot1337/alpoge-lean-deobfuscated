/- Reading edition
Proves that weighted lifts are closed under scaling, box sums and L² limits, and computes
their inner products, distances and masses from scale weights and density profiles.
-/

module

public import P.AuxiliaryBounds.G.GrowthCompatibilityLiftStructure
public import P.AuxiliaryBounds.T.TransportIsometryAndGeneratorOrthogonality

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (asymptotic_dist_le_dist asymptotic_dist_nonneg asymptotic_dist_triangle)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

namespace LinearCombinations
variable [W.IsDense] {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
  {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L)
include hγ hL
theorem degree_smul2 (c : ℝ≥0) : degree4 D η l j (c * ϱ) (c • γ) L = c • degree4 D η l j ϱ γ L := by
  have e : degreeWeight η l j (c * ϱ) (c • γ) = c • degreeWeight η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, degreeWeight]; split_ifs <;> simp [mul_add] <;> ring
  rw [degree4, degree4, e]; exact (weighted_digit_sum_add_smul_gram (is_admissible_weight_degree_weight hγ) (fun _ => isAdmissibleWeight.const 0) c hL).2.1
include hγ'
theorem degree_add : degree4 D η l j (ϱ + secondWeight) (γ + γ') L = degree4 D η l j ϱ γ L ⊞₂ degree4 D η l j secondWeight γ' L := by
  have e : degreeWeight η l j (ϱ + secondWeight) (γ + γ') = degreeWeight η l j ϱ γ + degreeWeight η l j secondWeight γ' := by
    funext i μ; simp only [Pi.add_apply, degreeWeight]; split_ifs <;> simp [add_mul] <;> ring
  rw [degree4, degree4, degree4, e]; exact (weighted_digit_sum_add_smul_gram (is_admissible_weight_degree_weight hγ) (is_admissible_weight_degree_weight hγ') 0 hL).1
theorem dist_degree_sq_eq_integral (h : Orthogonal2 p η l) :
    dist (degree4 D η l j ϱ γ L) (degree4 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p := by
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, gram_degree h hγ hγ hL, gram_degree h hγ' hγ' hL, gram_degree h hγ hγ' hL,
    ← (D.dimension_eq evenEmbedding).trans (D.measure_eq_log_measure (by have := h.hSevenLeP4; omega)), isAdmissibleWeight.integral_sub_sq_eq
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
private theorem tendsto_gram_left (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => pairing2 (x n) b) atTop (𝓝 (pairing2 a b)) := by
  exact (((MetricCone.continuous_inner2 (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem tendsto_box2 [CompleteCATZeroSpace X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => MetricCone.dist_box_eq_of_compatible _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem controlled_approx_of_tendsto2 {K : Type} [Field K] {M : FiniteRankModel.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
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
private theorem in_fixed_polar_of_controlled_approx_degree (h : Orthogonal2 p η l) {ϱ γ} (hγ : isAdmissibleWeight p γ) {x : W.M.F}
    (hx : ControlledApprox (prefixPartitionSum W (j + 1) L) x (degree4 D η l j ϱ γ L)) : InFixedPolar x := by
  have := (ControlledApprox.slotCompression hL (by have := h.hSevenLeP4; omega) (is_admissible_weight_degree_weight hγ) hx).1 0
  rwa [MetricCone.zero_smul', box_zero] at this
end Helpers

namespace GrowthLiftData
open _root_.AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DenseLattice hiding degree_smul2
open LinearCombinations
variable [W.IsDense] (O : GrowthLiftData D η l G) (h : Orthogonal2 p η l) (hG : Good D η l j G)
include h hG
theorem lift_up : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨isAdmissibleWeight.const 0, (hG.up_properties_of_le h j.le_succ).1, by simpa using (hG.up_properties_of_le h j.le_succ).2.2.1,
    fun L hL => by simp [gram_up_self h hG hL], by rw [O.Z.embed_base_eq_zero single_zero_one_ne_zero, box_zero, one_smul],
    fun L hL => (hG.controlled_approx_prepend_digit_and_up h hL).2⟩
theorem lift_prepend_digit : O.Lift 1 1 (prependDigit G) := by
  exact ⟨isAdmissibleWeight.const 1, hG.equivariant_polar_family_prepend_digit h, by simpa using hG.prepend_digit_le_partition_element h,
      fun L hL => by simp [(hG.prepend_digit_up_grams_and_polar h hL).1],
    by rw [O.map_prepend_digit_even_linear_form h hG (reduceCoeffs_basis_ne_zero 0), reduce_coeffs_basis, one_smul], fun L hL => (hG.controlled_approx_prepend_digit_and_up h hL).1⟩
variable {O} {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : DigitFamily W (j + 1)}
theorem Lift.map_apply_even_linear_form (hq : O.Lift ϱ γ q) {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) :
    O.inducedMap (q (evenForm a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduceCoeffs a) := by
  obtain ⟨g, rfl⟩ := exists_generator_with_first_vector ha
  have e := fun {x : DigitFamily W (j + 1)} (hx : Eqv x) => ((O.T.transfer_equivariant g _).trans (congrArg O.T.inducedMap.toFiltration3
    ((even_action_to_filtration g _).trans (hx.smul_apply_even_linear_form g (reduceCoeffs_basis_ne_zero 0))))).symm
  exact (e hq.symmetric2.eqv).trans ((congrArg _ hq.inducedMap).trans ((isoTransfer_add _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((isoTransfer_smul _ _ _ _).trans
    (congrArg _ (e (hG.up_properties_of_le h j.le_succ).1.eqv).symm))
    (by rw [← reduce_coeffs_basis (j := j) 0]; exact O.act_filtration_step h hG hq.weight3 g (reduceCoeffs_basis_ne_zero 0)))))
theorem Lift.eventually_matches_growth_apply (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (i : ℕ) : IsEventualGramLift G g (Finsupp.single i ϱ) (q (evenForm
    (basisImage g i))) := by
  exact eventually_matches_growth_single h hG g i hq.symmetric2.eqv hq.le hq.hGram4
private theorem Lift.apply_even_basis_zero_mem (hq : O.Lift ϱ γ q) : q (evenForm (basisVector 0)) ∈ eventualGramLiftClosure G 1 := by
  simpa only [identity_generator_eq_standard_coordinate] using (hq.eventually_matches_growth_apply h hG 1 0).apply_even_basis_zero_mem
theorem Lift.inner_eq_integral_mul (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') {L} (hL : Uniform2 L) :
    pairing2 (q L) (q' L) = ϱ * secondWeight * (j * logWindowWidth η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  have pl := O.gram_and_box_smul_growth_same_coord h hG (O.orthogonal_with_zero_gram_f h hG 1 hq.weight3 single_zero_one_ne_zero) (O.orthogonal_with_zero_gram_f h hG 1 hq'.weight3 single_zero_one_ne_zero) ϱ secondWeight
  simp only [identity_generator_eq_standard_coordinate] at pl
  rw [Eqv.inner_eq_integral_mul hq.symmetric2.eqv hq'.symmetric2.eqv (nondegenerate_even_linear_form_basis 0) hL, ← O.gram_map_map h hG (hq.apply_even_basis_zero_mem h hG) (hq'.apply_even_basis_zero_mem h hG),
    hq.inducedMap, hq'.inducedMap, pl.1, O.Z.gram_F_F_same hq.weight3 hq'.weight3 single_zero_one_ne_zero, O.extendedGroupLaw h hG]
theorem Lift.dist_eq2 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : Uniform2 L) :
    dist (q L) (q' L) = dist (degree4 D η l j ϱ γ L) (degree4 D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [dist_sq_eq_norm_sq_sub_inner, ← inner_self, hq.inner_eq_integral_mul h hG hq hL, hq'.inner_eq_integral_mul h hG hq' hL,
      hq.inner_eq_integral_mul h hG hq' hL,
    gram_degree h hq.weight3 hq.weight3 hL, gram_degree h hq'.weight3 hq'.weight3 hL, gram_degree h hq.weight3 hq'.weight3 hL]
theorem Lift.unique2 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[logMeasure p] γ') {L}
    (hL : Uniform2 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.dist_eq2 h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    dist_degree_sq_eq_integral hq.weight3 hq'.weight3 hL h, integral_sq_sub_eq_zero_of_ae_eq e]
theorem Lift.scaleParameter (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : Uniform2 L) :
    q (fun ω => β * L ω) = q L := by
  have hd : slotCompression p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [slot_compression_zero_eq_val_cast2]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : PrimePowerCoordSpace p j := (β : ZMod (p ^ (j + 1))) • basisVector 0 with haEq4
  have ha : reduceCoeffs a ≠ 0 := by rw [haEq4, reduce_coeffs_smul, reduce_coeffs_basis]; exact smul_ne_zero hd single_zero_one_ne_zero
  have fa : evenForm a = fun ω => β * evenForm (basisVector 0 : PrimePowerCoordSpace p j) ω := by rw [haEq4]; exact linear_form_smul (ι := evenEmbedding) _ _
  obtain ⟨g, hg⟩ := exists_generator_with_first_vector ha
  have hQMem : q (evenForm a) ∈ eventualGramLiftClosure G 1 := hg ▸ (IsEventualGramLift.congr h hG (hq.eventually_matches_growth_apply h hG g 0) (by
    rw [signed_coordinate_sum_single_zero_nonneg, signed_coordinate_sum_single_zero_nonneg, hg, identity_generator_eq_standard_coordinate, fa, partitionElement_eq_of_refines (fun _ _ e => congrArg (β.1 * ·) e)
      fun _ _ e => (Units.mul_right_inj β).1 e] : _ = weightedBoxSum W evenEmbedding 1 (Finsupp.single 0 ϱ))).apply_even_basis_zero_mem
  obtain ⟨σ, rfl⟩ := Uniform2.conj (nondegenerate_even_linear_form_basis (j := j) 0) hL
  rw [← hq.symmetric2.eqv σ _ (nondegenerate_even_linear_form_basis 0), show (fun ω => β.1 * rename2 σ (evenForm (basisVector 0 : PrimePowerCoordSpace p j)) ω) = rename2 σ
      (evenForm a) by
    rw [fa]; rfl, ← hq.symmetric2.eqv σ _ (nondegenerate_even_linear_form ha), O.eq_of_map_eq h hG hQMem (hq.apply_even_basis_zero_mem h hG) (by
    rw [hq.map_apply_even_linear_form h hG ha, hq.inducedMap, GrowthLiftData.G', GrowthLiftData.G', fa,
      (hG.up_properties_of_le h j.le_succ).2.2.2.1 β _ (nondegenerate_even_linear_form_basis 0), haEq4, reduce_coeffs_smul, reduce_coeffs_basis,
          O.Z.F_smul_digit hq.weight3 hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E := by
  exact ⟨hq.weight3.smul c, ⟨hq.symmetric2.eqv.smul c, fun E hE u hu =>
      (inner_smul_left2 c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.symmetric2.outputNode E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL => by rw [inner_smul_left2, hq.hGram4 L hL]; push_cast; ring,
    by beta_reduce; rw [O.transfer_smul2 c, hq.inducedMap, smul_box, smul_smul, O.Z.F_smul_weight hq.weight3 c single_zero_one_ne_zero],
    fun L hL => by
      rw [degree_smul2 hq.weight3 hL c]
      exact (asymptotic_dist_smul _ _ _ c).trans (by rw [(hq.controlled_approx_of_same_point L hL : asymptoticDist _ _ _ = 0), mul_zero])⟩
private theorem Lift.controlled_approx_box (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') {L} (hL : Uniform2 L) :
    ControlledApprox (prefixPartitionSum W (j + 1) L) (q L ⊞₂ q' L) (degree4 D η l j (ϱ + secondWeight) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.exists_signed_digit_expansion2
  have k := prefix_sum_opposite_and_cancellation (D := D) hL hB
  rw [degree_add hq.weight3 hq'.weight3 hL]
  exact (gram_le_and_approx_box_of_approx k.1 (k.2.2.2.1 _ (is_admissible_weight_degree_weight hq.weight3)) (k.2.2.2.1 _
      (is_admissible_weight_degree_weight hq'.weight3))
    (hq.controlled_approx_of_same_point L hL) (hq'.controlled_approx_of_same_point L hL)).2 ((gram_degree h hq.weight3 hq'.weight3 hL).trans
        (hq.inner_eq_integral_mul h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') : O.Lift (ϱ + secondWeight)
    (γ + γ') fun E => q E ⊞₂ q' E := by
  have hN : ∀ L, Uniform2 L → InFixedPolar (q L ⊞₂ q' L) := fun L hL =>
    in_fixed_polar_of_controlled_approx_degree hL h (hq.weight3.add hq'.weight3) (hq.controlled_approx_box h hG hq' hL)
  have pl := O.gram_and_box_smul_growth_same_coord h hG (O.orthogonal_with_zero_gram_f h hG 1 hq.weight3 single_zero_one_ne_zero) (O.orthogonal_with_zero_gram_f h hG 1 hq'.weight3 single_zero_one_ne_zero) ϱ secondWeight
  simp only [identity_generator_eq_standard_coordinate] at pl
  refine ⟨hq.weight3.add hq'.weight3, ⟨hq.symmetric2.eqv.box hq'.symmetric2.eqv, hN⟩, fun E E' hE => ?_, fun L hL => ?_,
    ?_, fun L hL => hq.controlled_approx_box h hG hq' hL⟩
  · have hS : Uniform2 (pair2 (fun ω => E ω + E' ω) E') := hE.pair_add_comp_left id
    have pr := fun {Z} (hDataZ : Uniform2 (pair2 Z E')) => indep_product_formulas hDataZ.linear_independent_of_cover (hq.symmetric2.outputNode _ hDataZ.of_pair_left)
      (hq'.symmetric2.outputNode _ hDataZ.of_pair_left) (hN _ hDataZ.of_pair_left) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hDataZ.of_pair_left) (hq'.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hDataZ.of_pair_left)
      ((partitionElement_equivariant.smul ϱ).perm_apply_eq_of_fixes_torsion hE.snd) ((partitionElement_equivariant.smul secondWeight).perm_apply_eq_of_fixes_torsion hE.snd)
    beta_reduce
    rw [← smul_box_smul_same, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.exists_signed_digit_expansion2
    have k := prefix_sum_opposite_and_cancellation (D := D) hL hB
    have u := (gram_le_and_approx_box_of_approx k.1 (k.2.2.2.1 _ (is_admissible_weight_degree_weight (hq.weight3.add hq'.weight3)))
      (k.2.2.2.1 _ (is_admissible_weight_degree_weight (ϱ := 1) (isAdmissibleWeight.const 0)))
      (hq.controlled_approx_box h hG hq' hL) (hG.controlled_approx_prepend_digit_and_up h hL).2).1.trans_eq
      (gram_degree (γ' := 0) h (hq.weight3.add hq'.weight3) (isAdmissibleWeight.const 0) hL)
    have lo := inner_box_left_of_compatible (G.up (j + 1) L) (q L) (q' L)
    rw [inner_comm (G.up _ L) (q L), inner_comm (G.up _ L) (q' L), inner_comm (G.up _ L), hq.hGram4 L hL,
      hq'.hGram4 L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.map_box2 h hG (hq.apply_even_basis_zero_mem h hG) (hq'.apply_even_basis_zero_mem h hG), hq.inducedMap, hq'.inducedMap, pl.2,
        O.Z.F_add_weight hq.weight3 hq'.weight3 single_zero_one_ne_zero]
theorem exists_lift_of_tendsto_integral_sq_sub {weightSeq : ℕ → ℝ → ℝ≥0} {qs : ℕ → DigitFamily W (j + 1)} (hq : ∀ n, O.Lift ϱ (weightSeq n)
    (qs n))
    (hγ : isAdmissibleWeight p γ) (e : Tendsto (fun n => ∫ μ, ((weightSeq n μ : ℝ) - γ μ) ^ 2 ∂logMeasure p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : Uniform2 L) => tendsto_of_dist_sq_tendsto_zero e fun n => dist_degree_sq_eq_integral (D := D) (ϱ := ϱ)
      (j := j) (hq n).weight3 hγ hL h
  have ql := fun {L} (hL : Uniform2 L) => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn => ((hq m).dist_eq2 h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have hNondegenerateSpec := fun {L} (hL : Uniform2 L) => controlled_approx_of_tendsto2 (ql hL) (dl hL) fun n => (hq n).controlled_approx_of_same_point _ hL
  refine ⟨fun L => limUnder atTop (qs · L), hγ, ⟨fun g E hE => ?_, fun E hE => in_fixed_polar_of_controlled_approx_degree hE h hγ
      (hNondegenerateSpec hE)⟩,
    fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => hNondegenerateSpec hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n => (hq n).symmetric2.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (tendsto_box2 (ql (hE.pair_add_comp_left id).of_pair_left) tendsto_const_nhds)
      ((tendsto_box2 (ql hE.of_pair_left) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (tendsto_gram_left (ql hL) _)
      (tendsto_const_nhds.congr fun n => ((hq n).hGram4 L hL).symm)
  · exact tendsto_nhds_unique (O.T.inducedMap.lipschitz_one_transfer.continuous.tendsto _ |>.comp (ql (nondegenerate_even_linear_form_basis 0)))
      ((tendsto_box2 tendsto_const_nhds (tendsto_of_dist_sq_tendsto_zero e fun n => by
        rw [O.Z.dist_F_sq_eq_integral (hq n).weight3 hγ single_zero_one_ne_zero, O.extendedGroupLaw h hG])).congr fun n => (hq n).inducedMap.symm)
theorem Lift.mass2 (hq : O.Lift ϱ γ q) {L} (hL : Uniform2 L) :
    pairing2 (partitionValue W L) (q L) = ϱ * (j * logWindowWidth η) + ∫ μ, (γ μ : ℝ) ∂logMeasure p := by
  have top := (coordinate_expansion_is_even_linear_form (p := p) (j := j) 1 0).top (W := W)
  have hHomIntertwines := (eventually_matches_growth_partition_element h hG 1 0).apply_even_basis_zero_mem
  have hWeightedSumIntertwines := (eventually_matches_signed_coordinate_sum h hG 1 (Finsupp.single 0 (-1))).apply_even_basis_zero_mem
  have mG := (eventually_matches_growth_up h hG 1 0).apply_even_basis_zero_mem
  have hZeroZeroEq := O.mass_eq_one h hG hq.weight3 0 0
  rw [signed_coordinate_sum_single_neg] at hWeightedSumIntertwines
  simp only [identity_generator_eq_standard_coordinate] at top hHomIntertwines mG
  rw [← top] at hHomIntertwines
  have o := O.map_box2 h hG hWeightedSumIntertwines hHomIntertwines
  rw [neg_box_top_eq_zero] at o
  rw [Eqv.inner_eq_integral_mul partitionElement_equivariant hq.symmetric2.eqv (nondegenerate_even_linear_form_basis 0) hL, ← top, ← O.gram_map_map h hG hHomIntertwines (hq.apply_even_basis_zero_mem h hG), hq.inducedMap,
    MetricCone.Orthogonal2.inner_box_of_compatible ((box_comm _ _).trans (o.symm.trans O.T.inducedMap.transfer_zero))
        (MetricCone.Orthogonal2.smul ?_ ϱ) ?_, inner_smul_right2,
    O.gram_map_map h hG hHomIntertwines mG, hZeroZeroEq.1, if_pos rfl, top, (hG.up_properties_of_le h j.le_succ).2.2.2.2.1 _ (nondegenerate_even_linear_form_basis 0),
        O.extendedGroupLaw h hG]
  · rw [MetricCone.Orthogonal2, O.gram_map_map h hG mG hHomIntertwines, O.gram_map_map h hG mG hWeightedSumIntertwines, add_comm]
    exact orthogonal_of_on (((hG.up_properties_of_le h j.le_succ).1.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_even_linear_form_basis 0)).on (le_of_eq
        (coordinate_expansion_is_even_linear_form 1 0).symm))
  · rw [MetricCone.Orthogonal2, inner_comm, inner_comm _ (O.inducedMap _), hZeroZeroEq.1, hZeroZeroEq.2, add_neg_cancel]
end GrowthLiftData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
