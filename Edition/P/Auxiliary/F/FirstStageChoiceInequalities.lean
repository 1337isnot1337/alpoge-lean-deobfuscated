/- Reading edition
Verifies first-stage parameter inequalities for divisibility, admissible scales, routing
capacity, index cardinalities and the size bounds needed for the construction.
-/

module

public import P.Auxiliary.D.DerivedChoiceParameterGrowthBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Choice
open Log2 FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)

variable {k : ConstParams} {hFirstTerm : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k hFirstTerm P g)
include h

theorem one_le_I_one : 1 ≤ P.I₁ := by orthogonal_point_hyp h
theorem three_le_two_pow_I_one : 0 + 3 ≤ 2 ^ P.I₁ := by
  unpackBounds h
  proveSizeBound h
theorem one_le_Co : 1 ≤ P.Co := h.scale2.Co.lo.scaled_adjoint_product_nonneg
theorem K_mul_Co_le_first_aux_constant : k.K * P.Co ≤ P.offsetBound := by
  unpackBounds h
  proveSizeBound h
theorem first_cubic_bound_le_no : k.n₀ * (P.Co + P.offsetBound) ^ 3 ≤ P.no := by
  unpackBounds h
  proveSizeBound h
theorem no_dvd_two_pow_l_succ : P.no ∣ 2 ^ (P.l + 1) := by
  rw [h.scale2.no]
  exact pow_dvd_pow _ (by orthogonal_point_hyp h)
theorem K_mul_no_le_two_pow_l_succ : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  unpackBounds h
  proveSizeBound h
theorem first_scaled_no_le_D_one : k.K * (P.Co + P.offsetBound) * P.no ≤ P.D₁ := by
  unpackBounds h
  proveSizeBound h
theorem one_le_gamma_one : 1 ≤ P.γ₁ := h.scale2.γ₁.lo.scaled_adjoint_product_nonneg
theorem gamma_one_le_two_pow_I_one : P.γ₁ ≤ 2 ^ P.I₁ := by
  unpackBounds h
  proveSizeBound h
theorem first_offset_lt_two_pow_first_width : 6561 + k.a * P.I₁ < 2 ^ P.zetaEq := by
  unpackBounds h
  proveSizeBound h
theorem scaled_gamma_one_le_two_pow_l_succ : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  unpackBounds h
  proveSizeBound h
theorem first_offset_add_width_le_q_one : 6561 + k.a * P.I₁ + P.zetaEq ≤ P.q₁ := by orthogonal_point_hyp h
theorem a_add_thousand_le_q_one : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.paramBound
  orthogonal_point_hyp h
theorem l_succ_le_q_one : P.l + 1 ≤ P.q₁ := by orthogonal_point_hyp h
theorem rank_index_count_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.auxWidth) ≤ P.y := by
  unpackBounds h
  proveSizeBound h
theorem scaled_y_le_two_pow_T_prime : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  unpackBounds h
  proveSizeBound h
theorem scaled_sigma_one_le_n_one : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  unpackBounds h
  proveSizeBound h
theorem first_scale_cost_le_first_height :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * size2 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.firstScale := by
  unpackBounds h
  proveSizeBound h
theorem first_admissible_scale : (gadgetParams k.K P.Co P.offsetBound (P.l + 1)).AdmissibleScale P.firstScale (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have : Lower (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    (h.scale2.Co.lo.mul (.two_pow _)).isBetweenAt_of_affine h.small_parameters.K h.K (by orthogonal_point_hyp h)
  have : Lower (P.offsetBound * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    (h.scale2.offsetBound.lo.mul (.two_pow _)).isBetweenAt_of_affine h.small_parameters.K h.K (by orthogonal_point_hyp h)
  simp only [GadgetParams.AdmissibleScale, gadgetParams]
  unpackBounds h
  constructor <;> proveSizeBound h
theorem first_combined_count_bound : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.auxWidth) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.BlockIndex) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  unpackBounds h
  proveSizeBound h
theorem one_le_y : 1 ≤ P.y := h.scale2.y.lo.scaled_adjoint_product_nonneg
theorem D_one_pos : 0 < P.D₁ := h.scale2.D₁.lo.scaled_adjoint_product_nonneg
theorem D_one_le_D : P.D₁ ≤ P.D := by
  unpackBounds h
  proveSizeBound h
theorem h_le_first_height : P.h ≤ P.firstScale := by
  unpackBounds h
  proveSizeBound h
theorem first_height_le_second_height : P.firstScale ≤ P.secondScaleBound := by
  unpackBounds h
  proveSizeBound h

theorem coeffAbsSum2 : 0 < P.q := h.scale2.q.lo.scaled_adjoint_product_nonneg
theorem routing_lower_bound : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  unpackBounds h
  proveSizeBound h
theorem routing_index_count_le_two_pow_T : (P.H + 1) * P.π + P.firstRadius * 2 + P.auxWidth ≤ 2 ^ P.T := by
  unpackBounds h
  proveSizeBound h
theorem routing_cost_le_q_mul_overflow : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.inWidth := by
  have : Upper (Nat.log 2 P.q + 1) g.ν := h.small ((Nat.succ_le_succ h.scale2.q.up.log_two_le).trans (by orthogonal_point_hyp h))
  unpackBounds h
  proveSizeBound h
theorem overflow_le_bucket_capacity : P.inWidth ≤ (P.H + 1) * P.π := by
  unpackBounds h
  proveSizeBound h
theorem H_succ_le_two_pow_b : P.H + 1 ≤ 2 ^ P.b := by
  unpackBounds h
  proveSizeBound h
theorem b_le_T : P.b ≤ P.T := by orthogonal_point_hyp h
theorem ten_pow_eight_le_T : 10 ^ 8 ≤ P.T := by
  unpackBounds h
  proveSizeBound h
theorem b1 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  unpackBounds h
  proveSizeBound h
theorem b2 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.firstRadius * 2 ^ P.T) := by
  unpackBounds h
  proveSizeBound h
theorem first_index_card_le_two_pow_T : card (P.FirstSlots k) ≤ 2 ^ P.T := by
  unpackBounds h
  proveSizeBound h
theorem first_construction_cost_le_size : (P.k₀ + k.e * P.I₁ + P.firstRadius + P.auxWidth + (P.H + 1) * (P.π + card P.BlockIndex *
      (2 ^ (k.a * P.I₁ + 1) + card (P.FirstGadget k) + card (P.FirstSlots k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.zetaEq +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.xc := by
  unpackBounds h
  proveSizeBound h
theorem first_size_le_two_pow_T : P.xc ≤ 2 ^ P.T := by
  unpackBounds h
  proveSizeBound h

end AuxiliaryTheory.SignedSumProduct.Choice
