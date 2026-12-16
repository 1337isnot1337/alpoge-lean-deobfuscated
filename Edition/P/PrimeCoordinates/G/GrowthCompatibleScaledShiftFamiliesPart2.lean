/- Reading edition
Defines scaled shift families and shift corrections over projective line points, and
relates their transported images to graph elements. Combines norm and growth estimates to
bound the transported family's line norm.
-/

module

public import P.PrimeCoordinates.G.GraphSubgroupNormAndCancellationPart2
public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBasesPart2
import P.PrimeCoordinates.D.DigitCoordinateGrowthSumsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}
variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace NatPrimes
omit [W.IsDense] in
theorem sum_gram_le_projective_op_gram {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, pairing2 (z v) u ≤ pairing2 (fibreInterp p C z s) u := by
  simpa only [fibreInterp, Finset.sum_map, Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective _] using
    sum_gram_le_supportFiberLimit p (C.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s) u
omit [W.IsDense] in
theorem projective_basis_vector_ne_zero (v : OnePoint (ZMod p)) :
    pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [pencilLine] using DFunLike.congr_fun e 1
  | coe s => simpa [pencilLine] using DFunLike.congr_fun e 0
omit [W.IsDense] in
theorem energy_eq_norm_sq_scaled_profile {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) (c : ℝ≥0) :
    B.lineNormSq c = norm2 (fibreInterp p Finset.univ
      (fun v => B.F (c • 1) (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [TransportedFamily.lineNormSq, Admissibility.projective_op_congr _ fun v _ =>
    (B.F_smul_weight (show isAdmissibleWeight p 1 from isAdmissibleWeight.const 1) c (projective_basis_vector_ne_zero v)).symm]
omit [W.IsDense] in
theorem nondegenerate_basis_pair : Uniform2 (pair2 (evenLinearForm (basisVector 0 : LevelVector p j)) (evenLinearForm (basisVector 1 : LevelVector p j))) :=
  Locality.nondegenerate_comp_equiv (nondegenerate_generator_family (1 : LinearGroup p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))
theorem degree_smul2 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {L : SampleDomain → ZMod (p ^ (j + 1))}
    (hL : Uniform2 L) :
    degree4 D η l j c (c • γ) L = c • degree4 D η l j 1 γ L := by
  have hp := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [degree4, degree4, ← (weighted_digit_sum_linear_and_gram hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [transitionWeights, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
def scaledShiftFamily (G : LevelFunction W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  component2 (fun L => c • prependDigit G L) (fun L => c • G.up (j + 1) L) (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector 1))

omit [W.IsDense] in
theorem scaledShiftFamily_apply (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    scaledShiftFamily G c v = c • prependDigit G (evenLinearForm (projectiveLift j v)) ⊞₂ c • G.up (j + 1) (evenLinearForm (projectiveCompanionLift j v)) := by
  rw [even_linear_form_projective_lift, even_linear_form_companion_lift]
  rfl
variable (h : WindowParameterBounds p η l) (hG : Good D η l j G)
include h hG

theorem norm_from_zero_sq_bound (c : ℝ≥0) : norm2 (fibreInterp p Finset.univ (scaledShiftFamily G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * dyadicScale η) +
      (D.B evenEmbedding).lineNormSq c := by
  have one : isAdmissibleWeight p (1 : ℝ → ℝ≥0) := isAdmissibleWeight.const 1
  have hSmulApprox : ∀ {Ξ x y : W.M.F}, ControlledApprox Ξ x y → ControlledApprox Ξ (c • x) (c • y) := fun e => by
    rw [ControlledApprox, asymptotic_dist_smul, show asymptoticDist _ _ _ = 0 from e, mul_zero]
  refine (shiftedStep_norm_and_approx h (one.smul c)
    (fun g E hE => by beta_reduce; rw [smul_comm, (hG.prepend_digit_symmetric h).eqv g E hE])
    (fun g E hE => by beta_reduce; rw [smul_comm, (up_symmetric h hG).eqv g E hE])
    (fun L hL => by rw [degree_smul2 c one hL]; exact hSmulApprox (hG.prepend_and_up_controlled_approx h hL).1) (fun L hL => by
      have e := degree_smul2 (D := D) (η := η) (l := l) c (show isAdmissibleWeight p 0 from isAdmissibleWeight.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ hSmulApprox (hG.prepend_and_up_controlled_approx h hL).2) nondegenerate_basis_pair _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [energy_eq_norm_sq_scaled_profile,
    (exists_projective_norm_integrand _).choose_spec.2.2 _ (D.B evenEmbedding) _ _ (linear_independent_basis_pair zero_ne_one) _ (one.smul c),
    D.dimension_eq, D.measure_eq_canonical (le_trans (by norm_num) h.hScaledBound8)]
theorem single_weight_conditions (g : LinearGroup p j) (i : ℕ) (c : ℝ≥0) :
    EventuallyMatchesGrowth G g (Finsupp.single i c) (c • prependDigit G (evenLinearForm (survives g i))) ∧
    EventuallyMatchesGrowth G g (Finsupp.single i c) (c • G.up (j + 1) (evenLinearForm (survives g i))) := by
  rw [← (by simp : (c : ℝ) • Finsupp.single i (1 : ℝ) = Finsupp.single i (c : ℝ))]
  constructor <;> refine EventuallyMatchesGrowth.smul h hG ?_ c
  · simpa using eventualEquality_single_weight h hG g i (hG.prepend_digit_symmetric h).eqv (ϱ := 1) (by simpa using hG.prepend_digit_le_partition h)
      (by simpa using fun _ hL => (hG.prepend_up_gram_and_nonpositive h hL).1)
  · simpa using eventualEquality_single_weight h hG g i (up_symmetric h hG).eqv (ϱ := 1)
      (by simpa using (hG.up_properties h j.le_succ).2.2.1)
      (by simpa [inner_self] using fun L (hL : Uniform2 L) =>
        hG.norm_sq_eq_weighted_step_sum h (hL.comp (balanced_reduce j.le_succ)))
theorem scaledShiftFamily_weight_conditions (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    EventuallyMatchesGrowth G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (scaledShiftFamily G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := exists_basis_change_projective_lifts (j := j) v
  have hu := (single_weight_conditions h hG g 0 c).1.box h hG (single_weight_conditions h hG g 1 c).2
  rw [h0, h1, ← scaledShiftFamily_apply] at hu
  refine hu.congr h hG (weightedSum_eq_of_span_eq h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [Finsupp.single_apply] <;> omega
end NatPrimes

namespace GrowthActionCompatibility
variable (O : GrowthActionCompatibility D η l G) (h : WindowParameterBounds p η l) (hG : Good D η l j G)
open NatPrimes
include h hG

omit h hG [W.IsDense] in
def scaledComponent (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (projectiveCompanionLift j v) ⊞₂ O.G' (projectiveLift j v))

private theorem shiftCorrection_eq_smul_graph (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.scaledComponent c v = c • O.inducedMap (truncatedSum G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := exists_basis_change_projective_lifts (j := j) v
  rw [scaledComponent, ← h0, ← h1, smul_box, ← O.T.transfer_smul2, ← O.T.transfer_smul2, ← (map_preserves_cone_geometry h hG O.T
      (subset_closure ⟨_, (single_weight_conditions h hG g 1 c).2⟩)
      (subset_closure ⟨_, (single_weight_conditions h hG g 0 c).2⟩)).2.1,
    ← smul_box, O.T.transfer_smul2, box_comm, truncatedSum, (by decide : Finset.range 2 = {0, 1}),
    generatorSum_eq_of_span_eq h hG 1 g _ _ hs.symm, ExpansionWitness,
    finsetBoxSum_erase_index g (i := 0) (by simp) fun l => up_polar_fixed h hG (reduce_basis_image_ne_zero g l),
    Finset.erase_insert (by simp), MixedLift.finsetBoxSum_singleton]

theorem shiftCorrection_and_image_split (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.isCancelledAll (O.scaledComponent c v) ∧ O.inducedMap (scaledShiftFamily G c v) =
    O.Z.F (c • 1) (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.scaledComponent c v := by
  obtain ⟨g, h0, h1, -⟩ := exists_basis_change_projective_lifts (j := j) v
  have k := fun i => O.cancelled_growth_of_reduce_ne_zero h hG (reduce_basis_image_ne_zero g i)
  have one : isAdmissibleWeight p (1 : ℝ → ℝ≥0) := isAdmissibleWeight.const 1
  obtain ⟨φ, hφ, hPhiSpec⟩ := exists_homogeneous_chart_numerator (reduce_basis_image_ne_zero g 0)
  have cone := O.Z.isFibreClosedCone_cancelled.cone
  rw [scaledComponent, scaledShiftFamily_apply, ← reduce_coeffs_projective_lift (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(map_preserves_cone_geometry h hG O.T (subset_closure ⟨_, (single_weight_conditions h hG g 0 c).1⟩)
    (subset_closure ⟨_, (single_weight_conditions h hG g 1 c).2⟩)).2.1, O.T.transfer_smul2, O.graph_prepend_digit_eq_growth_add_F h hG (reduce_basis_image_ne_zero g 0),
    O.Z.F_smul_weight one c (reduce_basis_image_ne_zero g 0)]
  rw [← smul_box, ← smul_box]
  exact congrArg _ ((box_comm _ _).trans (((O.Z.of_equiv2 one hφ hPhiSpec).box_add_assoc (k 1 _ φ hφ hPhiSpec)
    (k 0 _ φ hφ hPhiSpec)).symm.trans (box_comm _ _)))
theorem shiftCorrection_norm_sq_lower (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * dyadicScale η) ≤ norm2 (fibreInterp p C (O.scaledComponent c) s) ^ 2 := by
  have hP : j * dyadicScale η = norm2 (O.inducedMap (truncatedSum G 2)) ^ 2 / 2 := by
    rw [O.norm_graph_map, ← inner_self, gram_hasOppositePairs_self h hG]
    norm_num
  have lo := sum_gram_le_projective_op_gram C (O.scaledComponent c) s (O.inducedMap (truncatedSum G 2))
  simp only [O.shiftCorrection_eq_smul_graph h hG, inner_smul_left2, inner_self, Finset.sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)))),
    sq_nonneg (norm2 (fibreInterp p C (O.scaledComponent c) s) - C.card * c * norm2 (O.inducedMap (truncatedSum G 2)))]
theorem energy_le_reference_energy (c : ℝ≥0) : O.Z.lineNormSq c ≤ (D.B evenEmbedding).lineNormSq c := by
  have one : isAdmissibleWeight p (1 : ℝ → ℝ≥0) := isAdmissibleWeight.const 1
  have sp := O.Z.projective_box_split_orthogonal (linear_independent_basis_pair zero_ne_one) (one.smul c) Finset.univ
    (O.scaledComponent c) (fun v _ => (O.shiftCorrection_and_image_split h hG c v).1) OnePoint.infty
  have up := norm_from_zero_sq_bound h hG c
  have e := map_projective_evaluation h hG O.T Finset.univ (fun v _ => scaledShiftFamily_weight_conditions h hG c v) OnePoint.infty
  rw [← O.norm_graph_map] at up
  rw [show O.inducedMap (fibreInterp p Finset.univ (scaledShiftFamily G c) OnePoint.infty) = _ from e,
    Admissibility.projective_op_congr _ (fun v _ => (O.shiftCorrection_and_image_split h hG c v).2), sp.1, normOf_box_sq, sp.2] at up
  rw [energy_eq_norm_sq_scaled_profile]
  linarith [O.shiftCorrection_norm_sq_lower h hG c Finset.univ OnePoint.infty]
theorem extendedGroupLaw : O.Z.m = logMeasure p := by
  rw [← D.measure_eq_canonical (le_trans (by norm_num) h.hScaledBound8), ← D.dimension_eq evenEmbedding]
  refine O.Z.measure_eq_of_lineNormSq_le (D.B evenEmbedding) ?_ (O.energy_le_reference_energy h hG)
  have hMassUniv : (D.B evenEmbedding).m.real Set.univ = Real.log p := by
    rw [D.dimension_eq]
    exact D.measure_finite_support_mass.2.2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.measure_univ_eq_log h hG).trans hMassUniv.symm)
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
