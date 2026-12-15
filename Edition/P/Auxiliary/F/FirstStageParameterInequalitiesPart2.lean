/- Reading edition
Records the numerical inequalities satisfied by first-stage parameter choices, including
positivity, divisibility, exponential capacity bounds, and admissible scale conditions,
each derived from the unpacked smallness hypotheses.
-/

module
public import P.Auxiliary.D.DerivedParameterUpperBoundsPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Choice
open Log2 FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k choiceData P g)
include h

theorem one_le_I_one : 1 ≤ P.I₁ := by
  simplify_choice_constraints h
theorem three_le_two_pow_I_one : 0 + 3 ≤ 2 ^ P.I₁ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem one_le_Co : 1 ≤ P.Co := by
  exact h.scale2.Co.lo.scaled_adjoint_product_nonneg
theorem K_mul_Co_le_first_aux_constant : k.K * P.Co ≤ P.coefficientScale := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_cubic_bound_le_no : k.n₀ * (P.Co + P.coefficientScale) ^ 3 ≤ P.no := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem no_dvd_two_pow_l_succ : P.no ∣ 2 ^ (P.l + 1) := by
  rw [show P.no = _ from h.scale2.no]; exact pow_dvd_pow 2 (by simplify_choice_constraints h)
theorem K_mul_no_le_two_pow_l_succ : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_scaled_no_le_D_one : k.K * (P.Co + P.coefficientScale) * P.no ≤ P.D₁ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem one_le_gamma_one : 1 ≤ P.γ₁ := by
  exact h.scale2.γ₁.lo.scaled_adjoint_product_nonneg
theorem gamma_one_le_two_pow_I_one : P.γ₁ ≤ 2 ^ P.I₁ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_offset_lt_two_pow_first_width : 6561 + k.a * P.I₁ < 2 ^ P.zetaEq := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_gamma_one_le_two_pow_l_succ : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_offset_add_width_le_q_one : 6561 + k.a * P.I₁ + P.zetaEq ≤ P.q₁ := by
  simplify_choice_constraints h
theorem a_add_thousand_le_q_one : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.hParameterSumBound; simplify_choice_constraints h
theorem l_succ_le_q_one : P.l + 1 ≤ P.q₁ := by
  simplify_choice_constraints h
theorem rank_index_count_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.layoutScale) ≤ P.y := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_y_le_two_pow_T_prime : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_sigma_one_le_n_one : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_scale_cost_le_first_height :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * size2 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.firstScale := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_admissible_scale : (gadgetParams k.K P.Co P.coefficientScale (P.l + 1)).AdmissibleScale P.firstScale (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have hK := h.K
  have e₁ : Lower (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    Lower.isBetweenAt_of_affine (Lower.mul h.scale2.Co.lo (Lower.two_pow _)) h.small_parameters.K (by omega) (by simplify_choice_constraints h)
  have e₂ : Lower (P.coefficientScale * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    Lower.isBetweenAt_of_affine (Lower.mul h.scale2.coefficientScale.lo (Lower.two_pow _)) h.small_parameters.K (by omega) (by simplify_choice_constraints h)
  simp only [GadgetParams.AdmissibleScale, gadgetParams]
  constructor <;> (extract_choice_bounds h; prove_choice_size_bound h)
theorem first_combined_count_bound : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.layoutScale) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.BlockIndex) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem one_le_y : 1 ≤ P.y := by
  exact h.scale2.y.lo.scaled_adjoint_product_nonneg
theorem D_one_pos : 0 < P.D₁ := by
  exact h.scale2.D₁.lo.scaled_adjoint_product_nonneg
theorem D_one_le_D : P.D₁ ≤ P.D := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem h_le_first_height : P.h ≤ P.firstScale := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_height_le_second_height : P.firstScale ≤ P.secondScaleBound := by
  extract_choice_bounds h; prove_choice_size_bound h

theorem coeffAbsSum2 : 0 < P.q := by
  exact h.scale2.q.lo.scaled_adjoint_product_nonneg
theorem routing_lower_bound : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem routing_index_count_le_two_pow_T : (P.H + 1) * P.π + P.firstRadius * 2 + P.layoutScale ≤ 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem routing_cost_le_q_mul_overflow : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.baseScale2 := by
  have hq : Upper (Nat.log 2 P.q + 1) g.ν := h.small (by have := h.scale2.q.up.log_two_le; simplify_choice_constraints h)
  extract_choice_bounds h; prove_choice_size_bound h
theorem overflow_le_bucket_capacity : P.baseScale2 ≤ (P.H + 1) * P.π := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem H_succ_le_two_pow_b : P.H + 1 ≤ 2 ^ P.b := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem b_le_T : P.b ≤ P.T := by
  simplify_choice_constraints h
theorem ten_pow_eight_le_T : 10 ^ 8 ≤ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem b1 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem b2 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.firstRadius * 2 ^ P.T) := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_index_card_le_two_pow_T : card (P.FirstSlots k) ≤ 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_construction_cost_le_size : (P.k₀ + k.e * P.I₁ + P.firstRadius + P.layoutScale + (P.H + 1) * (P.π + card P.BlockIndex *
      (2 ^ (k.a * P.I₁ + 1) + card (P.FirstGadget k) + card (P.FirstSlots k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.zetaEq +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.primeScale := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem first_size_le_two_pow_T : P.primeScale ≤ 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h

end AuxiliaryTheory.SignedSumProduct.Choice
