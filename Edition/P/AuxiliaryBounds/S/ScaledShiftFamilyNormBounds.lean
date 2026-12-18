/- Reading edition
Defines scaled shift families indexed by points of the projective line over 𝔽ₚ and bounds
the squared norm of their fibre interpolation by comparing Gram pairings with a reference
line norm.
-/

module

public import P.AuxiliaryBounds.O.OrthogonalTransportProperties
public import P.AuxiliaryBounds.C.CoefficientReductionModP
import P.AuxiliaryBounds.A.AdaptedExpansionsAndEventualGrowthGram

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (asymptoticDist asymptotic_dist_smul sum_gram_le_supportFiberLimit)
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
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}
variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

namespace DenseLattice
omit [W.IsDense] in
theorem sum_gram_le_projective_op_gram {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, pairing2 (z v) u ≤ pairing2 (fibreInterp p C z s) u := by
  simpa only [fibreInterp, Finset.sum_map, Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective _] using
    sum_gram_le_supportFiberLimit p (C.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s) u
omit [W.IsDense] in
theorem standard_pencil_line_ne_zero (v : OnePoint (ZMod p)) :
    pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [pencilLine] using DFunLike.congr_fun e 1
  | coe s => simpa [pencilLine] using DFunLike.congr_fun e 0
omit [W.IsDense] in
theorem line_norm_sq_eq_fibre_interp_norm_sq {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) (c : ℝ≥0) :
    B.lineNormSq c = norm2 (fibreInterp p Finset.univ
      (fun v => B.F (c • 1) (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [TransportedFamily.lineNormSq, Admissibility.projective_op_congr _ fun v _ =>
    (B.F_smul_weight (show isAdmissibleWeight p 1 from isAdmissibleWeight.const 1) c (standard_pencil_line_ne_zero v)).symm]
omit [W.IsDense] in
theorem nondegenerate_pair_evenLinearForm : Uniform2 (pair2 (evenForm (basisVector 0 : PrimePowerCoordSpace p j)) (evenForm (basisVector 1 : PrimePowerCoordSpace p j))) :=
  Locality.nondegenerate_comp_equiv (nondegenerate_even_linear_form_family (1 : LinearGroup p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))
theorem degree_smul2 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {L : SampleDomain → ZMod (p ^ (j + 1))}
    (hL : Uniform2 L) :
    degree4 D η l j c (c • γ) L = c • degree4 D η l j 1 γ L := by
  have hp := is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [degree4, degree4, ← (weighted_digit_sum_add_smul_gram hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [degreeWeight, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
def generatorShiftedStep (G : DigitFamily W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  component2 (fun L => c • prependDigit G L) (fun L => c • G.up (j + 1) L) (evenForm (basisVector 0)) (evenForm (basisVector 1))

omit [W.IsDense] in
theorem scaled_shifted_step_apply (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    generatorShiftedStep G c v = c • prependDigit G (evenForm (projectiveLineVector j v)) ⊞₂ c • G.up (j + 1) (evenForm (projectiveCompanionVector j v)) := by
  rw [even_linear_form_projective_line_vector, even_linear_form_projective_companion]
  rfl
variable (h : WindowBounds p η l) (hG : Good D η l j G)
include h hG

theorem norm_sq_fibre_interp_scaled_shifted_step_le (c : ℝ≥0) : norm2 (fibreInterp p Finset.univ (generatorShiftedStep G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * logWindowWidth η) +
      (D.B evenEmbedding).lineNormSq c := by
  have one : isAdmissibleWeight p (1 : ℝ → ℝ≥0) := isAdmissibleWeight.const 1
  have hSmulApprox : ∀ {Ξ x y : W.M.F}, ControlledApprox Ξ x y → ControlledApprox Ξ (c • x) (c • y) := fun e => by
    rw [ControlledApprox, asymptotic_dist_smul, show asymptoticDist _ _ _ = 0 from e, mul_zero]
  refine (fibre_interp_shifted_step_approx_and_polar h (one.smul c)
    (fun g E hE => by beta_reduce; rw [smul_comm, (hG.equivariant_polar_family_prepend_digit h).eqv g E hE])
    (fun g E hE => by beta_reduce; rw [smul_comm, (equivariant_polar_family_level h hG).eqv g E hE])
    (fun L hL => by rw [degree_smul2 c one hL]; exact hSmulApprox (hG.controlled_approx_prepend_digit_and_up h hL).1) (fun L hL => by
      have e := degree_smul2 (D := D) (η := η) (l := l) c (show isAdmissibleWeight p 0 from isAdmissibleWeight.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ hSmulApprox (hG.controlled_approx_prepend_digit_and_up h hL).2) nondegenerate_pair_evenLinearForm _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [line_norm_sq_eq_fibre_interp_norm_sq,
    (exists_integrand_fibre_interp_norm_sq _).choose_spec.2.2 _ (D.B evenEmbedding) _ _ (linearIndependent_single_pair zero_ne_one) _ (one.smul c),
    D.dimension_eq, D.measure_eq_log_measure (le_trans (by norm_num) h.hSevenLeP4)]
theorem eventually_matches_growth_prepend_and_up (g : LinearGroup p j) (i : ℕ) (c : ℝ≥0) :
    IsEventualGramLift G g (Finsupp.single i c) (c • prependDigit G (evenForm (basisImage g i))) ∧
    IsEventualGramLift G g (Finsupp.single i c) (c • G.up (j + 1) (evenForm (basisImage g i))) := by
  rw [← (by simp : (c : ℝ) • Finsupp.single i (1 : ℝ) = Finsupp.single i (c : ℝ))]
  constructor <;> refine IsEventualGramLift.smul h hG ?_ c
  · simpa using eventually_matches_growth_single h hG g i (hG.equivariant_polar_family_prepend_digit h).eqv (ϱ := 1) (by simpa using hG.prepend_digit_le_partition_element h)
      (by simpa using fun _ hL => (hG.prepend_digit_up_grams_and_polar h hL).1)
  · simpa using eventually_matches_growth_single h hG g i (equivariant_polar_family_level h hG).eqv (ϱ := 1)
      (by simpa using (hG.up_properties_of_le h j.le_succ).2.2.1)
      (by simpa [inner_self] using fun L (hL : Uniform2 L) =>
        hG.norm_sq_eq_weighted_step_sum h (hL.comp (balanced_reduce j.le_succ)))
theorem eventually_matches_growth_scaled_step (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    IsEventualGramLift G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (generatorShiftedStep G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := exists_projective_generators_preserving_span (j := j) v
  have hu := (eventually_matches_growth_prepend_and_up h hG g 0 c).1.box h hG (eventually_matches_growth_prepend_and_up h hG g 1 c).2
  rw [h0, h1, ← scaled_shifted_step_apply] at hu
  refine hu.congr h hG (signed_coordinate_sum_eq_of_span_eq h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [Finsupp.single_apply] <;> omega
end DenseLattice

namespace GrowthLiftData
variable (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G)
open DenseLattice
include h hG

omit h hG [W.IsDense] in
def scaledProjectivePair (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (projectiveCompanionVector j v) ⊞₂ O.G' (projectiveLineVector j v))

private theorem scaled_projective_pair_eq_smul_map (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.scaledProjectivePair c v = c • O.inducedMap (initialLiftSum G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := exists_projective_generators_preserving_span (j := j) v
  rw [scaledProjectivePair, ← h0, ← h1, smul_box, ← O.T.transfer_smul2, ← O.T.transfer_smul2, ← (to_filtration_dist_add_gram h hG O.T
      (subset_closure ⟨_, (eventually_matches_growth_prepend_and_up h hG g 1 c).2⟩)
      (subset_closure ⟨_, (eventually_matches_growth_prepend_and_up h hG g 0 c).2⟩)).2.1,
    ← smul_box, O.T.transfer_smul2, box_comm, initialLiftSum, (by decide : Finset.range 2 = {0, 1}),
    transformed_growth_sum_eq_of_span_eq h hG 1 g _ _ hs.symm, basisLiftSum,
    finset_box_sum_eq_box_erase g (i := 0) (by simp) fun l => up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g l),
    Finset.erase_insert (by simp), MixedLift.finsetBoxSum_singleton]

theorem scaled_projective_pair_cancel_and_shift (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.isCancelledAll (O.scaledProjectivePair c v) ∧ O.inducedMap (generatorShiftedStep G c v) =
    O.Z.F (c • 1) (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.scaledProjectivePair c v := by
  obtain ⟨g, h0, h1, -⟩ := exists_projective_generators_preserving_span (j := j) v
  have k := fun i => O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduce_coeffs_survives_ne_zero g i)
  have one : isAdmissibleWeight p (1 : ℝ → ℝ≥0) := isAdmissibleWeight.const 1
  obtain ⟨φ, hφ, hPhiSpec⟩ := exists_homogeneous_chart_numerator (reduce_coeffs_survives_ne_zero g 0)
  have cone := O.Z.isFibreClosedCone_cancelled.cone
  rw [scaledProjectivePair, scaled_shifted_step_apply, ← reduce_coeffs_projective_line_vector (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(to_filtration_dist_add_gram h hG O.T (subset_closure ⟨_, (eventually_matches_growth_prepend_and_up h hG g 0 c).1⟩)
    (subset_closure ⟨_, (eventually_matches_growth_prepend_and_up h hG g 1 c).2⟩)).2.1, O.T.transfer_smul2, O.map_prepend_digit_even_linear_form h hG (reduce_coeffs_survives_ne_zero g 0),
    O.Z.F_smul_weight one c (reduce_coeffs_survives_ne_zero g 0)]
  rw [← smul_box, ← smul_box]
  exact congrArg _ ((box_comm _ _).trans (((O.Z.of_equiv2 one hφ hPhiSpec).box_add_assoc (k 1 _ φ hφ hPhiSpec)
    (k 0 _ φ hφ hPhiSpec)).symm.trans (box_comm _ _)))
theorem le_norm_sq_fibre_interp_scaled_pair (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * logWindowWidth η) ≤ norm2 (fibreInterp p C (O.scaledProjectivePair c) s) ^ 2 := by
  have hP : j * logWindowWidth η = norm2 (O.inducedMap (initialLiftSum G 2)) ^ 2 / 2 := by
    rw [O.norm_from_zero_map, ← inner_self, gram_growth_sum_self h hG]
    norm_num
  have lo := sum_gram_le_projective_op_gram C (O.scaledProjectivePair c) s (O.inducedMap (initialLiftSum G 2))
  simp only [O.scaled_projective_pair_eq_smul_map h hG, inner_smul_left2, inner_self, Finset.sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)))),
    sq_nonneg (norm2 (fibreInterp p C (O.scaledProjectivePair c) s) - C.card * c * norm2 (O.inducedMap (initialLiftSum G 2)))]
theorem line_norm_sq_le_even_line_norm_sq (c : ℝ≥0) : O.Z.lineNormSq c ≤ (D.B evenEmbedding).lineNormSq c := by
  have one : isAdmissibleWeight p (1 : ℝ → ℝ≥0) := isAdmissibleWeight.const 1
  have sp := O.Z.fibre_interp_add_of_fixed (linearIndependent_single_pair zero_ne_one) (one.smul c) Finset.univ
    (O.scaledProjectivePair c) (fun v _ => (O.scaled_projective_pair_cancel_and_shift h hG c v).1) OnePoint.infty
  have up := norm_sq_fibre_interp_scaled_shifted_step_le h hG c
  have e := map_fibre_interp h hG O.T Finset.univ (fun v _ => eventually_matches_growth_scaled_step h hG c v) OnePoint.infty
  rw [← O.norm_from_zero_map] at up
  rw [show O.inducedMap (fibreInterp p Finset.univ (generatorShiftedStep G c) OnePoint.infty) = _ from e,
    Admissibility.projective_op_congr _ (fun v _ => (O.scaled_projective_pair_cancel_and_shift h hG c v).2), sp.1, normOf_box_sq, sp.2] at up
  rw [line_norm_sq_eq_fibre_interp_norm_sq]
  linarith [O.le_norm_sq_fibre_interp_scaled_pair h hG c Finset.univ OnePoint.infty]
theorem extendedGroupLaw : O.Z.m = logMeasure p := by
  rw [← D.measure_eq_log_measure (le_trans (by norm_num) h.hSevenLeP4), ← D.dimension_eq evenEmbedding]
  refine O.Z.measure_eq_of_lineNormSq_le (D.B evenEmbedding) ?_ (O.line_norm_sq_le_even_line_norm_sq h hG)
  have hMassUniv : (D.B evenEmbedding).m.real Set.univ = Real.log p := by
    rw [D.dimension_eq]
    exact D.measure_finite_support_and_mass.2.2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.measure_real_univ_eq_log h hG).trans hMassUniv.symm)
end GrowthLiftData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
