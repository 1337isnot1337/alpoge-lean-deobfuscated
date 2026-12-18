/- Reading edition
Combines cancellation and decompositions of opposite coordinate filtrations to compute
their Gram pairings with weighted coordinate elements as signed integrals on matching
indices and zero otherwise.
-/

module

public import P.PrimeCoordinates.G.GroupActionOnLimitElements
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
theorem orthogonal_neg_top_of_on {B : CoordBlock} {x : W.M.F} (hx : B.On2 x) : MetricCone.PairingSumZero (B.neg2 W) (B.top W) x :=
  MetricCone.PairingSumZero.symm ((B.isOpposite_top_neg.compatible_iff_inner_add_eq_zero x).1 (CoordBlock.cancelsOnSteps_of_on hx))

omit [W.IsDense] in
theorem neg_box_top (B : CoordBlock) : B.neg2 W ⊞₂ B.top W = 0 := (box_comm _ _).trans B.isOpposite_top_neg

theorem box_neg_of_box_eq_top {B : CoordBlock} {x x' : W.M.F} (hx : B.On2 x) (hx' : B.On2 x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.neg2 W) ⊞₂ (x ⊞₂ B.neg2 W) = B.neg2 W := by
  have of_equiv2 := neg_box_top (W := W) B
  rw [← PairingSumZero.box_assoc2 of_equiv2 (PairingSumZero.box of_equiv2 (orthogonal_neg_top_of_on hx') (compatible_self_of_box_eq_zero of_equiv2)) (orthogonal_neg_top_of_on hx), box_comm _ x,
    ← PairingSumZero.box_assoc2 of_equiv2 (orthogonal_neg_top_of_on hx) (orthogonal_neg_top_of_on hx'), e, B.isOpposite_top_neg, zero_box]

variable (h : WindowParams p η l) (hG : Good D η l j G) (g : LinearGroup p j) (i : ℕ)
include h hG

theorem eventually_cancels_coordinate_steps : ∀ᶠ n in atTop, Filtration2.CancelsOnSteps ((coordinateExpansion evenEmbedding g i).top W) ((coordinateExpansion evenEmbedding g i).neg2 W) (truncatedSum G n) := by
  filter_upwards [truncatedSum_eventually_split h hG g i] with n hn
  have of_equiv2 := (coordinateExpansion evenEmbedding g i).isOpposite_top_neg (W := W)
  rw [hn, of_equiv2.compatible_iff_inner_add_eq_zero]
  exact PairingSumZero.box of_equiv2 (orthogonal_neg_top_of_on (on_of_fixed_coord (up_polar_fixed h hG (reduce_basis_image_ne_zero g i)).2)).symm
    ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 (CoordBlock.cancelsOnSteps_of_adapted (isAdapted_erase_sum h hG g i _)))

theorem eventually_gram_neg_and_box_neg : ∀ᶠ n in atTop, pairing2 (truncatedSum G n) ((coordinateExpansion evenEmbedding g i).neg2 W) = -(j * windowLogWidth η) ∧
    ∀ x, (coordinateExpansion evenEmbedding g i).On2 x → pairing2 (truncatedSum G n) (x ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) = pairing2 (truncatedSum G n) x - j * windowLogWidth η := by
  filter_upwards [eventually_cancels_coordinate_steps h hG g i, gram_partitionElement_eventually h hG (reduce_basis_image_ne_zero g i)] with n hn e
  have par := ((coordinateExpansion evenEmbedding g i).isOpposite_top_neg.compatible_iff_inner_add_eq_zero _).1 hn
  have e' : pairing2 (truncatedSum G n) ((coordinateExpansion evenEmbedding g i).neg2 W) = -(j * windowLogWidth η) := by
    rw [(expansion_is_generator g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [PairingSumZero.inner_box_right_of_pairingSumZero (neg_box_top _) (orthogonal_neg_top_of_on hx) (MetricCone.PairingSumZero.symm par), e', sub_eq_add_neg]⟩

theorem eventually_gram_remainder_zero : ∀ᶠ n in atTop, pairing2 (truncatedSum G n) (tailComplementSum D η l j (evenLinearForm (basisImage g i))) = 0 :=
  (tail_opposite_eventually_orthogonal h hG g i).2.mono fun _ hn => by rw [← submoduleValue_bot h hG, (hn _ bot_le).1]

theorem successor_box_remainder_eq_top : prependDigit G (evenLinearForm (basisImage g i)) ⊞₂ tailComplementSum D η l j (evenLinearForm (basisImage g i)) = (coordinateExpansion evenEmbedding g i).top W := by
  rw [(expansion_is_generator g i).top, hG.prepend_box_tail_complement h (nondegenerate_lifted_coord g i)]

theorem gram_up_remainder_box_neg : pairing2 (G.up (j + 1) (evenLinearForm (basisImage g i))) (tailComplementSum D η l j (evenLinearForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) =
    -(j * windowLogWidth η) := by
  have par := orthogonal_neg_top_of_on (on_of_fixed_coord (up_polar_fixed h hG (reduce_basis_image_ne_zero g i)).2)
  rw [PairingSumZero.inner_box_right_of_pairingSumZero (neg_box_top _) (orthogonal_neg_top_of_on (on_of_fixed_coord (correction_polar_fixed h hG (reduce_basis_image_ne_zero g i)).2)) par, inner_comm,
    (hG.prepend_up_gram_and_nonpositive h (nondegenerate_lifted_coord g i)).2.1]
  rw [MetricCone.PairingSumZero, (expansion_is_generator g i).top, inner_comm _ (partitionValue W _),
    (hG.up_properties h j.le_succ).2.2.2.2.1 _ (nondegenerate_lifted_coord g i)] at par
  linarith
end SignedCoordinate

namespace GrowthActionCompatibility
variable (O : GrowthActionCompatibility D η l G) (h : WindowParams p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
open SignedCoordinate
include h hG

theorem split_top (g : LinearGroup p j) (i : ℕ) : O.inducedMap ((coordinateExpansion evenEmbedding g i).top W) =
    (O.G' (basisImage g i) ⊞₂ O.Z.F 1 (reduceCoeffs (basisImage g i))) ⊞₂ O.inducedMap (tailComplementSum D η l j (evenLinearForm (basisImage g i))) := by
  have ha := reduce_basis_image_ne_zero g i
  rw [← O.graph_prepend_digit_eq_growth_add_F h hG ha, ← successor_box_remainder_eq_top h hG]
  refine (O.T.transfer_dist_box_of_additivity ?_).2
  filter_upwards [gram_partitionElement_eventually h hG ha, gram_lift_eventually h hG ha, eventually_gram_remainder_zero h hG g i] with n e₁ e₂ e₃
  rw [successor_box_remainder_eq_top h hG, (expansion_is_generator g i).top, e₁, e₂, e₃, add_zero]

theorem split_neg (g : LinearGroup p j) (i : ℕ) : O.inducedMap ((coordinateExpansion evenEmbedding g i).neg2 W) =
    O.inducedMap (tailComplementSum D η l j (evenLinearForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) ⊞₂ O.inducedMap (prependDigit G (evenLinearForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) := by
  have ha := reduce_basis_image_ne_zero g i
  have hf := on_of_fixed_coord (lift_polar_fixed h hG ha).2
  have hC := on_of_fixed_coord (correction_polar_fixed h hG ha).2
  have e := box_neg_of_box_eq_top hf hC (successor_box_remainder_eq_top h hG g i)
  refine (congrArg _ e.symm).trans (O.T.transfer_dist_box_of_additivity ?_).2
  filter_upwards [eventually_gram_neg_and_box_neg h hG g i, gram_lift_eventually h hG ha, eventually_gram_remainder_zero h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem map_remainder_box_neg_one (i : ℕ) : O.inducedMap (tailComplementSum D η l j (evenLinearForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.lowerSumExcept 1 i := by
  have ha := reduce_basis_image_ne_zero (1 : LinearGroup p j) i
  have hf := lift_polar_fixed h hG ha
  have hC := correction_polar_fixed h hG ha
  obtain ⟨-, hN, hon, -⟩ := opposite_of_box_eq_top ⟨hf.1, on_of_fixed_coord hf.2⟩ ⟨hC.1, on_of_fixed_coord hC.2⟩ (successor_box_remainder_eq_top h hG 1 i)
  have hGramUpRemNeg := gram_up_remainder_box_neg h hG 1 i
  have hEvEq : ∀ᶠ n in atTop, pairing2 (truncatedSum G n) (tailComplementSum D η l j (evenLinearForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) =
      -(j * windowLogWidth η) := by
    filter_upwards [eventually_gram_neg_and_box_neg h hG 1 i, eventually_gram_remainder_zero h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (on_of_fixed_coord hC.2), e₂, zero_sub]
  have hFunctionalEq2 : functionalElement D η l G (Finsupp.lapply i) =
      G.up (j + 1) (evenLinearForm (basisImage 1 i)) ⊞₂ (tailComplementSum D η l j (evenLinearForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) := liftFunctional_lapply h hG i
  generalize tailComplementSum D η l j (evenLinearForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W = v at *
  obtain ⟨iso, add⟩ := O.T.transfer_dist_box_of_additivity (u := G.up (j + 1) (evenLinearForm (basisImage 1 i))) (u' := v) (by
    filter_upwards [eventually_gram_liftFunctional_zero h hG (coordinate_form_admissible i), gram_up_eventually h hG ha, hEvEq] with n e₁ e₂ e₃
    rw [← hFunctionalEq2, e₁, e₂, e₃, add_neg_cancel])
  have hOppGrowthLower := O.opposite_growth_lower_sum_except h hG 1 i
  have h₁ : pairing2 (O.inducedMap v) (O.G' (basisImage 1 i)) = -(j * windowLogWidth η) := by
    rw [inner_comm, pairing2, O.norm_graph_map, O.norm_graph_map, iso]
    exact hGramUpRemNeg
  have h₂ : j * windowLogWidth η ≤ pairing2 (O.inducedMap v) (O.lowerSumExcept 1 i) := O.le_gram_lower_sum_except h hG 1 i (hEvEq.mono fun n hn => by
    rw [hn, inner_comm, gram_eq_zero_of_on_adapted hN hon (isAdapted_erase_sum h hG 1 i _), zero_sub, neg_neg])
  have par : MetricCone.PairingSumZero (O.G' (basisImage 1 i)) (O.lowerSumExcept 1 i) (O.inducedMap v) := le_antisymm (hOppGrowthLower.inner_add_inner_nonpos _) (by linarith)
  rw [O.functional_eq _ (coordinate_form_admissible i), hFunctionalEq2, add, box_comm _ (O.T.inducedMap.toFiltration3 v)]
  exact (PairingSumZero.box_add_cancel_of_orthogonal hOppGrowthLower par).symm

include hγ
theorem gram_top_and_neg_at_identity (i i' : ℕ) :
    pairing2 (O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    pairing2 (O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := reduce_basis_image_ne_zero (1 : LinearGroup p j) i
  have hd : (Finsupp.single i' 1 : CoordSpace p) ≠ 0 := by simp
  have one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
  have hTailOrtho := (tail_opposite_eventually_orthogonal h hG 1 i).2
  have hGramEq : pairing2 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (reduceCoeffs (basisImage (1 : LinearGroup p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [basis_image_one, reduce_coeffs_basis]
    split_ifs with e
    · simp [e, O.Z.gram_F_F_same hγ one hd]
    · exact O.Z.gram_F_F_indep hγ one (linear_independent_basis_pair (Ne.symm e))
  have hGramFH : pairing2 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.gram_F_H_of_ne_zero hγ one (coordinate_form_admissible i) (by simp [e])]
      simp
    · rw [O.Z.gram_F_H_of_eq_zero hγ one (coordinate_form_admissible i) hd (by simp [e]), neg_zero]
  have hGramGrowthZero := ((O.cancelled_growth_of_reduce_ne_zero h hG ha).pairings_eq_zero_and_cancels hγ).1 _ hd
  have hGramLowerZero := (O.lowElement_cancels_and_orthogonal h hG hγ 1 i hd).2
  have hMain := O.gram_F_graph_nonneg_of_vanishing h hG hγ (on_of_fixed_coord (correction_polar_fixed h hG ha).2) (hTailOrtho.mono fun _ hn subB hB => (hn subB hB).1) hd
  have pf := O.gram_F_graph_nonneg_of_vanishing h hG hγ ((on_closed_subcone _).1.box _ (on_of_fixed_coord (lift_polar_fixed h hG ha).2) _ (CoordBlock.on_top _).2)
    (hTailOrtho.mono fun _ hn subB hB => (hn subB hB).2) hd
  have le := (O.T.transfer_opposite_and_cancellation (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).isOpposite_top_neg (eventually_cancels_coordinate_steps h hG 1 i)).1.inner_add_inner_nonpos (O.Z.F γ (Finsupp.single i' 1))
  have top := O.split_top h hG 1 i
  have neg := O.split_neg h hG 1 i
  rw [O.map_remainder_box_neg_one h hG] at neg
  rw [inner_comm] at hGramGrowthZero hGramLowerZero
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := inner_add_le_inner_box z (O.G' (basisImage 1 i)) (O.Z.F 1 (reduceCoeffs (basisImage (1 : LinearGroup p j) i)))
  have t₂ := (inner_add_le_inner_box z _ _).trans_eq (congrArg (pairing2 z) top.symm)
  have n₁ := inner_add_le_inner_box z (O.Z.H 1 (Finsupp.lapply i)) (O.lowerSumExcept 1 i)
  have n₂ := (inner_add_le_inner_box z _ _).trans_eq (congrArg (pairing2 z) neg.symm)
  rw [inner_comm _ z, inner_comm _ z]
  constructor <;> linarith

theorem gram_inducedMap_coordinate (g : LinearGroup p j) (i i' : ℕ) :
    pairing2 (O.inducedMap ((coordinateExpansion evenEmbedding g i).top W)) (O.Z.F γ (reduceCoeffs (basisImage g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    pairing2 (O.inducedMap ((coordinateExpansion evenEmbedding g i).neg2 W)) (O.Z.F γ (reduceCoeffs (basisImage g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hExpandEq : coordinateExpansion evenEmbedding g i = (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).move (rho2 _ evenEmbedding g) := by simp [coordinateExpansion, CoordBlock.move]
  obtain ⟨top, neg⟩ := CoordBlock.move_top_neg (W := W) (rho2 _ evenEmbedding g) (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i)
  have act := O.toFiltration_F_weight h hG hγ g (reduce_basis_image_ne_zero 1 i')
  rw [basis_image_one, reduce_coeffs_basis] at act
  rw [hExpandEq, top, neg, ← even_coordinate_action_apply, ← even_coordinate_action_apply, inducedMap, inducedMap, ← O.T.transfer_equivariant, ← O.T.transfer_equivariant, ← act, gram_toFiltration, gram_toFiltration]
  exact O.gram_top_and_neg_at_identity h hG hγ i i'
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
