/- Reading edition
Combines an upper bound for a shifted projective family with a lower bound for its
correction term to compare squared norms and identify the resulting model parameter.
-/

module

public import P.PrimeCoordinates.G.GrowthActionCancellationAndSplitting
public import P.PrimeCoordinates.P.PrimePowerBasisAndProjectiveLifts
import P.PrimeCoordinates.A.AdaptedLiftSumGramComputations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}
variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace SignedCoordinate
omit [W.IsDense] in
theorem sum_gram_le_projective_op_gram {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, pairing2 (z v) u ≤ pairing2 (fibreInterp p C z s) u := by
  refine le_trans (le_of_eq ?_) (sum_gram_le_supportFiberLimit p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (embed2 p).injective v]

omit [W.IsDense] in
theorem basis_projective_direction_ne_zero (v : OnePoint (ZMod p)) : pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := exists_basis_change_projective_lifts (j := 0) v
  rw [← reduce_coeffs_projective_lift (j := 0), ← hg]
  exact reduce_basis_image_ne_zero g 0

omit [W.IsDense] in
theorem energy_eq_norm_sq_scaled_profile {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) (c : ℝ≥0) : B.lineNormSq c = norm2 (fibreInterp p Finset.univ
    (fun v => B.F (c • 1) (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
  simp only [B.F_smul_weight one c (basis_projective_direction_ne_zero _), TransportedFamily.lineNormSq]

omit [W.IsDense] in
theorem nondegenerate_basis_pair : Uniform2 (pair2 (evenLinearForm (basisVector 0 : LevelVector p j)) (evenLinearForm (basisVector 1 : LevelVector p j))) :=
  (nondegenerate_generator_family (1 : LinearGroup p j) (Fin.valEmbedding (n := 2))).comp (uniform_fibers_equiv (piFinTwoEquiv fun _ => _))

theorem degree_smul2 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    degree4 D η l j c (c • γ) L = c • degree4 D η l j 1 γ L := by
  have e : transitionWeights η l j c (c • γ) = c • transitionWeights η l j 1 γ := by
    funext i μ
    simp only [transitionWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [degree4, e]
  have weight3 := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (weighted_digit_sum_linear_and_gram weight3 weight3 c hL).2.1

def scaledShiftFamily (G : LevelFunction W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  component2 (fun L => c • prependDigit G L) (fun L => c • G.up (j + 1) L) (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector 1))

omit [W.IsDense] in
theorem scaledShiftFamily_apply (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    scaledShiftFamily G c v = c • prependDigit G (evenLinearForm (projectiveLift j v)) ⊞₂ c • G.up (j + 1) (evenLinearForm (projectiveCompanionLift j v)) := by
  rw [even_linear_form_projective_lift, even_linear_form_companion_lift]
  rfl

variable (h : Orthogonal2 p η l) (hG : Good D η l j G)
include h hG

theorem eventually_shear_eval_norm_le (c : ℝ≥0) : norm2 (fibreInterp p Finset.univ (scaledShiftFamily G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * dyadicScale η) + (D.B evenEmbedding).lineNormSq c := by
  have one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
  have eqv : ∀ {x : LevelFunction W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have controlled_approx_of_same_point : ∀ {Ξ x y : W.M.F}, ControlledApprox Ξ x y → ControlledApprox Ξ (c • x) (c • y) := fun hn => by
    rw [ControlledApprox, asymptotic_dist_smul, hn, mul_zero]
  have zero : ∀ L, Uniform2 L → degree4 D η l j c 0 L = c • degree4 D η l j 1 0 L := fun L hL => by
    rw [← degree_smul2 (γ := 0) c (isAdmissibleWeight.const 0) hL, _root_.smul_zero]
  have := (shiftedStep_norm_and_approx (D := D) h (one.smul c) (eqv (hG.prepend_digit_symmetric h).eqv) (eqv (up_symmetric h hG).eqv)
    (fun L hL => degree_smul2 (D := D) c one hL ▸ controlled_approx_of_same_point (hG.prepend_and_up_controlled_approx h hL).1)
    (fun L hL => zero L hL ▸ controlled_approx_of_same_point (hG.prepend_and_up_controlled_approx h hL).2)
    nondegenerate_basis_pair Finset.univ OnePoint.infty).1
  rwa [energy_eq_norm_sq_scaled_profile, (exists_projective_norm_integrand _).choose_spec.2.2 _ _ _ _ (linear_independent_basis_pair zero_ne_one) _ (one.smul c), D.mEq,
    D.measure_eq_canonical (by linarith [h.hLarge])]

theorem single_weight_conditions (g : LinearGroup p j) (i : ℕ) (c : ℝ≥0) : EventuallyMatchesGrowth G g (Finsupp.single i c) (c • prependDigit G (evenLinearForm (survives g i))) ∧
    EventuallyMatchesGrowth G g (Finsupp.single i c) (c • G.up (j + 1) (evenLinearForm (survives g i))) := by
  have eqv : ∀ {x : LevelFunction W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨eventualEquality_single_weight h hG g i (eqv (hG.prepend_digit_symmetric h).eqv) ((hG.prepend_digit_le_partition h).smul c) fun L hL => ?_,
    eventualEquality_single_weight h hG g i (eqv (up_symmetric h hG).eqv) ((hG.up_properties h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [inner_smul_left2, (hG.prepend_up_gram_and_nonpositive h hL).1]
  · rw [inner_smul_left2, inner_self, LevelFunction.up, hG.norm_sq_eq_weighted_step_sum h (hL.comp (balanced_reduce j.le_succ))]

theorem scaledShiftFamily_weight_conditions (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    EventuallyMatchesGrowth G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (scaledShiftFamily G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := exists_basis_change_projective_lifts (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [scaledShiftFamily_apply, ← h₀, ← h₁]
  exact ((single_weight_conditions h hG g 0 c).1.box h hG (single_weight_conditions h hG g 1 c).2).congr h hG
    (weightedSum_eq_of_span_eq h hG g 1 _ _ span c _ _ β β)
end SignedCoordinate

namespace GrowthActionCompatibility
variable (O : GrowthActionCompatibility D η l G) (h : Orthogonal2 p η l) (hG : Good D η l j G)
open SignedCoordinate
include h hG

omit h hG [W.IsDense] in
def shiftCorrection (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (projectiveCompanionLift j v) ⊞₂ O.G' (projectiveLift j v))

theorem shiftCorrection_and_image_split (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.isCancelledAll (O.shiftCorrection c v) ∧ O.inducedMap (scaledShiftFamily G c v) =
    O.Z.F (c • 1) (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.shiftCorrection c v := by
  obtain ⟨g, h₀, h₁, -⟩ := exists_basis_change_projective_lifts (j := j) v
  have one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
  have k₀ := O.cancelled_growth_of_reduce_ne_zero h hG (reduce_basis_image_ne_zero g 0)
  have k₁ := O.cancelled_growth_of_reduce_ne_zero h hG (reduce_basis_image_ne_zero g 1)
  have cone := O.Z.isFibreClosedCone_cancelled.cone
  rw [O.Z.F_smul_weight one c (basis_projective_direction_ne_zero v), ← reduce_coeffs_projective_lift (j := j), shiftCorrection, scaledShiftFamily_apply, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := exists_homogeneous_chart_numerator (reduce_basis_image_ne_zero g 0)
  have of_equiv2 := O.Z.of_equiv2 one hφ hd
  rw [inducedMap, (map_preserves_cone_geometry h hG O.T (subset_closure ⟨_, (single_weight_conditions h hG g 0 c).1⟩)
    (subset_closure ⟨_, (single_weight_conditions h hG g 1 c).2⟩)).2.1, O.T.transfer_smul2, O.T.transfer_smul2, ← smul_box, ← smul_box]
  congr 1
  rw [box_comm, box_comm (O.Z.F _ _),
    Orthogonal2.box_assoc2 of_equiv2 ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 (k₁ _ φ hφ hd)) ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 (k₀ _ φ hφ hd)),
    ← O.graph_prepend_digit_eq_growth_add_F h hG (reduce_basis_image_ne_zero g 0)]

theorem shiftCorrection_norm_sq_lower (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * dyadicScale η) ≤ norm2 (fibreInterp p C (O.shiftCorrection c) s) ^ 2 := by
  have hNormSum : norm2 (O.inducedMap (hasOppositePairs G 2)) ^ 2 = 2 * (j * dyadicScale η) := by
    rw [O.norm_graph_map, ← inner_self, gram_hasOppositePairs_self h hG, Nat.cast_ofNat]
  have hVarianceLeGram : ∀ a : LevelVector p j, reduceCoeffs a ≠ 0 → a.support ⊆ Finset.range 2 → j * dyadicScale η ≤ pairing2 (O.inducedMap (hasOppositePairs G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.gram_le_gram_graph_map _ _)
      rw [← submoduleValue_bot h hG, gram_submoduleValue_up h hG bot_le ha ha']
  have component2 : ∀ v, c * norm2 (O.inducedMap (hasOppositePairs G 2)) ^ 2 ≤ pairing2 (O.shiftCorrection c v) (O.inducedMap (hasOppositePairs G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := exists_basis_change_projective_lifts (j := j) v
    have := inner_box_left_of_compatible (O.inducedMap (hasOppositePairs G 2)) (O.G' (projectiveCompanionLift j v)) (O.G' (projectiveLift j v))
    have := hVarianceLeGram _ (h₀ ▸ reduce_basis_image_ne_zero g 0) (projective_lifts_support_subset v).1
    have := hVarianceLeGram _ (h₁ ▸ reduce_basis_image_ne_zero g 1) (projective_lifts_support_subset v).2
    rw [shiftCorrection, inner_smul_left2, inner_comm, hNormSum]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => component2 v).trans ((sum_gram_le_projective_op_gram C _ s _).trans
    ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * dyadicScale η), ← mul_assoc, mul_right_comm, ← hNormSum, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (normOf_nonneg _)) ?_ 2
  rcases (normOf_nonneg (O.inducedMap (hasOppositePairs G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact normOf_nonneg _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem energy_le_reference_energy (c : ℝ≥0) : O.Z.lineNormSq c ≤ (D.B evenEmbedding).lineNormSq c := by
  have one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
  have le := eventually_shear_eval_norm_le h hG c
  obtain ⟨split, trace_zero_on_real_span⟩ := O.Z.projective_box_split_orthogonal (linear_independent_basis_pair zero_ne_one) (one.smul c) Finset.univ (O.shiftCorrection c)
    (fun v _ => (O.shiftCorrection_and_image_split h hG c v).1) OnePoint.infty
  rw [← O.norm_graph_map, inducedMap, map_projective_evaluation h hG O.T _ fun v _ => scaledShiftFamily_weight_conditions h hG c v, funext fun v => (O.shiftCorrection_and_image_split h hG c v).2, split,
    normOf_box_sq, trace_zero_on_real_span, ← energy_eq_norm_sq_scaled_profile] at le
  linarith [O.shiftCorrection_norm_sq_lower h hG c Finset.univ OnePoint.infty]

theorem extendedGroupLaw : O.Z.m = logMeasure p := by
  rw [← D.measure_eq_canonical (by linarith [h.hLarge]), ← D.mEq evenEmbedding]
  refine O.Z.measure_eq_of_lineNormSq_le _ ?_ (O.energy_le_reference_energy h hG)
  rw [← measureReal_eq_measureReal_iff, O.measure_univ_eq_log h hG, D.mEq, D.measure_finite_support_mass.2.2]
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
