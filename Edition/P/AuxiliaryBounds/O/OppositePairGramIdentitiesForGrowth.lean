/- Reading edition
Establishes eventual gram identities between growth sums and the top and negated elements
of coordinate expansions, together with decompositions of their graph-subgroup images and
pairings against basis forms.
-/

module

public import P.AuxiliaryBounds.F.FiltrationActionCompatibility

import P.AuxiliaryBounds.A.AdaptedExpansionsAndEventualGrowthGram

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (move move_top_neg)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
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

theorem orthogonal_of_on {B : SignedDigitExpansion} {x : W.M.F} (hx : B.On2 x) : MetricCone.Orthogonal2 (B.neg2 W) (B.top W) x := by
  exact ((SignedDigitExpansion.of_equiv2 B).compatible_iff_params_ok.mp (SignedDigitExpansion.cancelsOnSteps_of_on hx)).symm

omit [W.IsDense] in
theorem neg_box_top_eq_zero (B : SignedDigitExpansion) : B.neg2 W ⊞₂ B.top W = 0 := by
  exact (SignedDigitExpansion.of_equiv2 (W := W) B).symm

theorem box_neg_box_neg_eq_neg_of_box_eq_top {B : SignedDigitExpansion} {x x' : W.M.F} (hx : B.On2 x) (hx' : B.On2 x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.neg2 W) ⊞₂ (x ⊞₂ B.neg2 W) = B.neg2 W := by
  have h0 := neg_box_top_eq_zero (W := W) B
  have ha := Orthogonal2.box h0 (orthogonal_of_on hx') (orthogonal_of_on (SignedDigitExpansion.on_top B).2)
  rw [← Orthogonal2.box_assoc2 h0 ha (orthogonal_of_on hx), box_comm (x' ⊞₂ B.neg2 W) x,
    ← Orthogonal2.box_assoc2 h0 (orthogonal_of_on hx) (orthogonal_of_on hx'), e, box_comm (B.top W), h0, zero_box]

variable (h : WindowBounds p η l) (hG : Good D η l j G) (g : LinearGroup p j) (i : ℕ)

include h hG

theorem cancels_on_steps_and_gram_properties :
    ∀ᶠ n in atTop, Filtration2.CancelsOnSteps ((coordinateExpansion evenEmbedding g i).top W) ((coordinateExpansion evenEmbedding g i).neg2 W) (initialLiftSum G n) := by
  filter_upwards [eventually_eq_up_box_transformed_growth_sum h hG g i] with n hn
  have o := SignedDigitExpansion.of_equiv2 (W := W) (coordinateExpansion evenEmbedding g i)
  rw [hn, o.compatible_iff_params_ok]
  exact Orthogonal2.box o (o.compatible_iff_params_ok.mp (SignedDigitExpansion.cancelsOnSteps_of_on (on_of_fixed_by_generator (up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g i)).2)))
    (o.compatible_iff_params_ok.mp (SignedDigitExpansion.cancelsOnSteps_of_adapted (is_adapted_transformed_growth_sum_erase h hG g i _)))

theorem eventually_gram_neg_and_box_neg : ∀ᶠ n in atTop, pairing2 (initialLiftSum G n) ((coordinateExpansion evenEmbedding g i).neg2 W) = -(j * logWindowWidth η) ∧
    ∀ x, (coordinateExpansion evenEmbedding g i).On2 x →
      pairing2 (initialLiftSum G n) (x ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) = pairing2 (initialLiftSum G n) x - j * logWindowWidth η := by
  filter_upwards [cancels_on_steps_and_gram_properties h hG g i, eventually_gram_partition_element h hG (reduce_coeffs_survives_ne_zero g i)] with n hk hF
  have hp : MetricCone.Orthogonal2 ((coordinateExpansion evenEmbedding g i).neg2 W) ((coordinateExpansion evenEmbedding g i).top W) (initialLiftSum G n) :=
    ((SignedDigitExpansion.of_equiv2 _).compatible_iff_params_ok.mp hk).symm
  have hn : pairing2 (initialLiftSum G n) ((coordinateExpansion evenEmbedding g i).neg2 W) = -(j * logWindowWidth η) := by
    have := hp; rw [MetricCone.Orthogonal2, (coordinate_expansion_is_even_linear_form g i).top] at this; linarith
  exact ⟨hn, fun x hx => by rw [Orthogonal2.inner_box_left_of_compatible (neg_box_top_eq_zero _) (orthogonal_of_on hx) hp, hn]; ring⟩

theorem eventually_gram_tail_complement_sum_eq_zero : ∀ᶠ n in atTop, pairing2 (initialLiftSum G n) (shiftedComplementSum D η l j (evenForm (basisImage g i))) = 0 :=
  (opposite_and_eventually_gram_eq_zero h hG g i).2.mono fun n hn => by rw [← subspace_lift_sum_bot h hG]; exact (hn ⊥ bot_le).1

theorem prepend_digit_box_tail_complement_eq_top : prependDigit G (evenForm (basisImage g i)) ⊞₂ shiftedComplementSum D η l j (evenForm (basisImage g i)) = (coordinateExpansion evenEmbedding g i).top W := by
  rw [(coordinate_expansion_is_even_linear_form g i).top]; exact Good.prepend_digit_box_tail_eq_partition_element h hG (even_generator_form_nondegenerate g i)

theorem gram_up_box_tail_complement_neg :
    pairing2 (G.up (j + 1) (evenForm (basisImage g i))) (shiftedComplementSum D η l j (evenForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) =
      -(j * logWindowWidth η) := by
  have hu := even_generator_form_nondegenerate (p := p) g i
  have hp := orthogonal_of_on (on_of_fixed_by_generator (up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g i)).2)
  rw [Orthogonal2.inner_box_left_of_compatible (neg_box_top_eq_zero _) (orthogonal_of_on (on_of_fixed_by_generator (tail_complement_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g i)).2)) hp, inner_comm,
    (Good.prepend_digit_up_grams_and_polar h hG hu).2.1]
  have hm := (Good.up_properties_of_le h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [MetricCone.Orthogonal2, (coordinate_expansion_is_even_linear_form g i).top, inner_comm _ (partitionValue W _)] at hp
  linarith

end DenseLattice

namespace GrowthLiftData

variable (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : isAdmissibleWeight p γ)

open DenseLattice

include h hG

theorem graph_subgroup_top_eq (g : LinearGroup p j) (i : ℕ) : O.inducedMap ((coordinateExpansion evenEmbedding g i).top W) =
    (O.G' (basisImage g i) ⊞₂ O.Z.F 1 (reduceCoeffs (basisImage g i))) ⊞₂ O.inducedMap (shiftedComplementSum D η l j (evenForm (basisImage g i))) := by
  have hd := reduce_coeffs_survives_ne_zero g i
  rw [← prepend_digit_box_tail_complement_eq_top h hG g i, ← map_prepend_digit_even_linear_form O h hG hd]
  refine (O.T.transfer_dist_box_of_additivity ?_).2
  filter_upwards [eventually_gram_partition_element h hG hd, eventually_gram_prepend_digit h hG hd, eventually_gram_tail_complement_sum_eq_zero h hG g i] with n a b c
  rw [prepend_digit_box_tail_complement_eq_top h hG g i, (coordinate_expansion_is_even_linear_form g i).top, a, b, c]; ring

theorem map_coordinate_neg_eq_box_complements (g : LinearGroup p j) (i : ℕ) : O.inducedMap ((coordinateExpansion evenEmbedding g i).neg2 W) =
    O.inducedMap (shiftedComplementSum D η l j (evenForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) ⊞₂
      O.inducedMap (prependDigit G (evenForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) := by
  have hd := reduce_coeffs_survives_ne_zero g i
  have hf := on_of_fixed_by_generator (prepend_digit_in_fixed_polar_and_fixed h hG hd).2
  have hC := on_of_fixed_by_generator (tail_complement_in_fixed_polar_and_fixed h hG hd).2
  have e := box_neg_box_neg_eq_neg_of_box_eq_top hf hC (prepend_digit_box_tail_complement_eq_top h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.transfer_dist_box_of_additivity ?_).2
  filter_upwards [eventually_gram_neg_and_box_neg h hG g i, eventually_gram_prepend_digit h hG hd, eventually_gram_tail_complement_sum_eq_zero h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring

theorem map_tail_box_neg_one_eq_h_box_opposite (i : ℕ) : O.inducedMap (shiftedComplementSum D η l j (evenForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.coordinateOpposite 1 i := by
  have hd := reduce_coeffs_survives_ne_zero (1 : LinearGroup p j) i
  have hC := on_of_fixed_by_generator (tail_complement_in_fixed_polar_and_fixed h hG hd).2
  have of_equiv2 := O.is_opposite_growth_coordinate h hG 1 i
  have hy := hyperplane_lift_lapply h hG (D := D) (η := η) (l := l) i
  have add : ∀ᶠ n in atTop, pairing2 (initialLiftSum G n) (G.up (j + 1) (evenForm (basisImage 1 i)) ⊞₂
      (shiftedComplementSum D η l j (evenForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W)) =
      pairing2 (initialLiftSum G n) (G.up (j + 1) (evenForm (basisImage 1 i))) +
        pairing2 (initialLiftSum G n) (shiftedComplementSum D η l j (evenForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) := by
    filter_upwards [eventually_gram_hyperplane_lift_eq_zero h hG (isAdmissibleForm_lapply i), eventually_gram_up h hG hd, eventually_gram_neg_and_box_neg h hG 1 i,
      eventually_gram_tail_complement_sum_eq_zero h hG 1 i] with n a b c e
    rw [identity_generator_eq_standard_coordinate, ← hy, a, ← identity_generator_eq_standard_coordinate, b, c.2 _ hC, e]; ring
  have k : Filtration2.CancelsOnSteps (O.G' (basisImage 1 i)) (O.coordinateOpposite 1 i)
      (O.inducedMap (shiftedComplementSum D η l j (evenForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W)) := by
    have off := is_adapted_transformed_growth_sum_erase h hG 1 i
    have h₁ := O.gram_le_gram_map_map (shiftedComplementSum D η l j (evenForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W)
      (G.up (j + 1) (evenForm (basisImage 1 i)))
    rw [inner_comm, gram_up_box_tail_complement_neg h hG] at h₁
    have h₂ := O.le_gram_map_opposite_of_eventually h hG 1 i (r := j * logWindowWidth η)
        (u := shiftedComplementSum D η l j (evenForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) <| by
      filter_upwards [eventually_gram_neg_and_box_neg h hG 1 i, eventually_gram_tail_complement_sum_eq_zero h hG 1 i] with n a c
      have hBoxIff := (SignedDigitExpansion.of_equiv2 (W := W) (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i)).compatible_iff_params_ok.mp
        (SignedDigitExpansion.cancelsOnSteps_of_adapted (off (Finset.range n)))
      rw [Orthogonal2.inner_box_left_of_compatible (neg_box_top_eq_zero _) (orthogonal_of_on hC) hBoxIff.symm, a.2 _ hC, c,
        inner_comm, gram_eq_zero_of_on_adapted (tail_complement_in_fixed_polar_and_fixed h hG hd).1 hC (off _), inner_comm,
        gram_eq_zero_of_on_adapted (SignedDigitExpansion.outputNode (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i)).2 (SignedDigitExpansion.on_top _).2 (off _)]
      linarith
    rw [of_equiv2.compatible_iff_inner_add_eq_zero]
    linarith [of_equiv2.inner_add_inner_nonpos (O.inducedMap (shiftedComplementSum D η l j (evenForm (basisImage 1 i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W))]
  rw [O.heightEq _ (isAdmissibleForm_lapply i), hy, ← identity_generator_eq_standard_coordinate, (O.T.transfer_dist_box_of_additivity add).2, box_comm (O.inducedMap _),
    of_equiv2.box_opposite_cancel k]

include hγ

theorem mass_eq_one (i i' : ℕ) :
    pairing2 (O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    pairing2 (O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (Finsupp.single i' 1 : CoordSpace p) ≠ 0 := by simp
  have e₁ : reduceCoeffs (basisImage (1 : LinearGroup p j) i) = Finsupp.single i 1 := by rw [identity_generator_eq_standard_coordinate, reduce_coeffs_basis]
  have hd := reduce_coeffs_survives_ne_zero (1 : LinearGroup p j) i
  have hC := on_of_fixed_by_generator (tail_complement_in_fixed_polar_and_fixed h hG hd).2
  have hBox := (on_closed_subcone (coordinateExpansion evenEmbedding 1 i)).1.box _ (on_of_fixed_by_generator (prepend_digit_in_fixed_polar_and_fixed h hG hd).2) _ (SignedDigitExpansion.on_top _).2
  have hStep := O.cancels_on_steps_f_and_gram_opposite_zero h hG hγ 1 i hd'
  have hTop := ((O.is_opposite_growth_coordinate h hG 1 i).compatible_iff_inner_add_eq_zero _).1 hStep.1
  have hTerm := (opposite_and_eventually_gram_eq_zero h hG 1 i).2
  have hResult := O.gram_f_map_nonneg_of_eventually_gram_zero h hG hγ hC (hTerm.mono fun n hn baseSubmodule hB => (hn baseSubmodule hB).1) hd'
  have pf := O.gram_f_map_nonneg_of_eventually_gram_zero h hG hγ hBox (hTerm.mono fun n hn baseSubmodule hB => (hn baseSubmodule hB).2) hd'
  have hGramFF : pairing2 (O.Z.F 1 (Finsupp.single i 1)) (O.Z.F γ (Finsupp.single i' 1)) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with hi
    · subst hi; rw [O.Z.gram_F_F_same (γ := 1) (γ' := γ) (isAdmissibleWeight.const 1) hγ hd']; simp
    · exact O.Z.gram_F_F_indep (γ := 1) (γ' := γ) (isAdmissibleWeight.const 1) hγ (linearIndependent_single_pair hi)
  have hGramFH : pairing2 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.gram_F_H_of_ne_zero (γ := γ) (γ' := 1) hγ (isAdmissibleWeight.const 1) (isAdmissibleForm_lapply i) (by simp)]; simp
    · rw [O.Z.gram_F_H_of_eq_zero (γ := γ) (γ' := 1) hγ (isAdmissibleWeight.const 1) (isAdmissibleForm_lapply i) hd'
        (by simp [hi]), neg_zero]
  have of_equiv2 : O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).top W) ⊞₂ O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) =
      0 := by
    rw [← (O.T.transfer_dist_box_of_additivity ?_).2, SignedDigitExpansion.of_equiv2]
    · exact FiniteRankModel.DimensionPreservingMap.transfer_zero _
    filter_upwards [eventually_gram_neg_and_box_neg h hG 1 i, eventually_gram_partition_element h hG hd] with n a b
    rw [SignedDigitExpansion.of_equiv2, inner_zero_right2, (coordinate_expansion_is_even_linear_form 1 i).top, b, a.1]; ring
  have s := inner_add_nonpos_of_box_eq_zero of_equiv2 (O.Z.F γ (Finsupp.single i' 1))
  have t₁ := inner_box_left_of_compatible (O.Z.F γ (Finsupp.single i' 1))
    (O.G' (basisImage 1 i) ⊞₂ O.Z.F 1 (reduceCoeffs (basisImage (1 : LinearGroup p j) i))) (O.inducedMap (shiftedComplementSum D η l j (evenForm (basisImage 1 i))))
  have t₂ := inner_box_left_of_compatible (O.Z.F γ (Finsupp.single i' 1)) (O.G' (basisImage 1 i))
    (O.Z.F 1 (reduceCoeffs (basisImage (1 : LinearGroup p j) i)))
  have n₁ := inner_box_left_of_compatible (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.coordinateOpposite 1 i)
    (O.inducedMap (prependDigit G (evenForm (basisImage (1 : LinearGroup p j) i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W))
  have n₂ := inner_box_left_of_compatible (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) (O.coordinateOpposite 1 i)
  rw [← graph_subgroup_top_eq O h hG, e₁] at t₁
  rw [e₁, inner_comm (O.Z.F γ _) (O.Z.F 1 _), hGramFF] at t₂
  rw [← map_tail_box_neg_one_eq_h_box_opposite O h hG, ← map_coordinate_neg_eq_box_complements O h hG] at n₁
  rw [hGramFH, ← map_tail_box_neg_one_eq_h_box_opposite O h hG] at n₂
  rw [inner_comm] at hStep
  rw [inner_comm (O.inducedMap _), inner_comm (O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W))]
  constructor <;> linarith [hStep.2]

theorem mass2 (g : LinearGroup p j) (i i' : ℕ) :
    pairing2 (O.inducedMap ((coordinateExpansion evenEmbedding g i).top W)) (O.Z.F γ (reduceCoeffs (basisImage g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    pairing2 (O.inducedMap ((coordinateExpansion evenEmbedding g i).neg2 W)) (O.Z.F γ (reduceCoeffs (basisImage g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hMoveEq : coordinateExpansion evenEmbedding g i = (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).move (rho2 _ evenEmbedding g) := by
    simp only [coordinateExpansion, SignedDigitExpansion.move, map_one, mul_one]
  have hd' : reduceCoeffs (basisVector i' : PrimePowerCoordSpace p j) ≠ 0 := by rw [reduce_coeffs_basis]; simp
  have hActEq : O.Z.F γ (reduceCoeffs (basisImage g i')) = O.T.b.toFiltration3 g (O.Z.F γ (Finsupp.single i' 1)) := by
    rw [← reduce_coeffs_basis, O.act_filtration_step h hG hγ g hd']
  have hTopEq : O.inducedMap ((coordinateExpansion evenEmbedding g i).top W) = O.T.b.toFiltration3 g (O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).top W)) := by
    rw [O.T.transfer_equivariant, even_action_to_filtration, hMoveEq, (SignedDigitExpansion.move_top_neg _ _).1]
  have en : O.inducedMap ((coordinateExpansion evenEmbedding g i).neg2 W) = O.T.b.toFiltration3 g (O.inducedMap ((coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W)) := by
    rw [O.T.transfer_equivariant, even_action_to_filtration, hMoveEq, (SignedDigitExpansion.move_top_neg _ _).2]
  rw [hActEq, hTopEq, en, gram_to_filtration2, gram_to_filtration2]; exact O.mass_eq_one h hG hγ i i'

end GrowthLiftData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
