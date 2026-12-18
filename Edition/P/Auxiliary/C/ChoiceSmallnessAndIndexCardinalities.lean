/- Reading edition
From Choice, derives Small2 and power-of-two Upper and Lower bounds on P.T,
P.logT, P.H, P.h, P.α, and layer cardinalities, plus Exact2 on card P.BlockIndex.
-/

module

public import P.Auxiliary.P.ParameterChoicesAndExpandedIdentities

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Choice
open Log2 FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k choiceData P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : Upper x g.ν := h.scale2.μ.of_le2 hx

structure Small2 (k : ConstParams) (choiceData : AuxConstants) (P : ParameterSet) (g : AuxiliaryParameters) : Prop where
  a : Upper k.a g.ν
  e : Upper k.e g.ν
  K : Upper k.K g.ν
  n₀ : Upper k.n₀ g.ν
  cp : Upper k.cp g.ν
  x : Upper choiceData.x g.ν
  C : Upper choiceData.C g.ν
  C₂ : Upper choiceData.C₂ g.ν
  C₃ : Upper choiceData.C₃ g.ν
  n₄ : Upper choiceData.n₀ g.ν
  β : Upper choiceData.β g.ν
  smallK : Upper choiceData.K g.ν
  ζ : Upper g.ζ g.ν
  τ : Upper g.τ g.ν
  I₁ : Upper P.I₁ g.ν
  I₂ : Upper P.I₂ g.ν
  l : Upper P.l g.ν
  l₂ : Upper P.l₂ g.ν
  firstWidth : Upper P.firstWidth g.ν
  q₁ : Upper P.q₁ g.ν
  d : Upper P.d g.ν
  Λ : Upper P.Λ g.ν

theorem small_parameters : Small2 k choiceData P g := by
  have := h.sc.sumSmall
  constructor <;> exact h.small (by simplify_choice_constraints h)

macro "split_choice_cases " h:ident : tactic => `(tactic| (cases Choice.scale2 $h; cases Choice.small_parameters $h))

theorem K_lower_bound : Lower k.K 0 := h.K
theorem T_upper_bound : Upper P.T (g.τ + 16) := by
  refine Upper.of_le2 (y := 16 * P.levelStepCount) ?_ (by simplify_choice_constraints h)
  split_choice_cases h
  weaken_choice_upper_bound h
theorem T_lower_bound : Lower P.T g.τ := by
  exact h.scale2.levelStepCount.lo.of_le2 (by simplify_choice_constraints h)
theorem triple_T_upper_bound : Upper (P.T + P.T + P.T) (2 * g.τ) := by
  have := h.T_upper_bound
  split_choice_cases h
  weaken_choice_upper_bound h
theorem log_T_add_two_le_mu : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := h.T_upper_bound.log_two_le
  simplify_choice_constraints h
theorem log_T_add_two_upper_bound : Upper (Nat.log 2 P.T + 2) g.ν := h.small h.log_T_add_two_le_mu
theorem logT_upper_bound : Upper P.logT g.ν := h.log_T_add_two_upper_bound.of_le2 (Nat.le_succ _)
theorem H_upper_bound : Upper P.H P.b := h.scale2.H.up.of_le2 (Nat.le_succ _)
theorem h_upper_bound : Upper P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  split_choice_cases h
  rw [h.h]
  weaken_choice_upper_bound h
theorem alpha_upper_bound : Upper (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  split_choice_cases h
  weaken_choice_upper_bound h
theorem alphaBound_upper_bound : Upper P.secondWidth g.α₀ := by
  have := h.alpha_upper_bound
  rw [h.lin.secondWidth]
  split_choice_cases h
  weaken_choice_upper_bound h
theorem first_dim_upper_bound : Upper (logCube (2 ^ (P.l + 1))) (3 * g.ν) := (Upper.two_pow _).logCube (h.small (by simplify_choice_constraints h))
theorem second_dim_upper_bound : Upper (logCube (2 ^ P.l₂)) (3 * g.ν) := (Upper.two_pow _).logCube (h.small (by simplify_choice_constraints h))

macro "collect_choice_parameters " h:ident : tactic => `(tactic|
  (split_choice_cases $h
   have := Choice.K_lower_bound $h; have := Choice.T_upper_bound $h; have := Choice.T_lower_bound $h; have := Choice.log_T_add_two_upper_bound $h
   have := Choice.logT_upper_bound $h; have := Choice.H_upper_bound $h; have := Choice.h_upper_bound $h; have := Choice.alpha_upper_bound $h
   have := Choice.alphaBound_upper_bound $h; have := Choice.first_dim_upper_bound $h; have := Choice.second_dim_upper_bound $h))

omit h in
theorem card_binary_vectors (n : ℕ) : card (BinaryVector n) = 2 ^ n := by simp

theorem first_index_card_upper_bound : Upper (card (P.FirstSlots k)) (g.A₁ + 3 * g.ν) := by
  rw [dyadic_output_card le_rfl]
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem first_aux_index_card_upper_bound : Upper (card (P.FirstGadget k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine Upper.of_le2 ?_ (dyadic_input_card_le le_rfl)
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem combined_index_card_upper_bound : Upper (card (P.FirstLayer k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.first_index_card_upper_bound
  have := h.first_aux_index_card_upper_bound
  rw [Fintype.card_sum, Fintype.card_prod (P.FirstSlots k), card_binary_vectors]
  collect_choice_parameters h
  weaken_choice_upper_bound h
omit h in
theorem combined_index_card_lower_bound : Lower (card (P.FirstLayer k)) (P.l + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.FirstSlots k), card_binary_vectors, dyadic_output_card le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
theorem second_index_card_upper_bound : Upper (card (P.SecondLayer k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (DyadicOutputIndex _ _), card_binary_vectors, dyadic_output_card le_rfl]
  refine Upper.of_le2 ?_ (Nat.add_le_add_right (dyadic_input_card_le le_rfl) _)
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem base_index_card_exact_power : Exact2 (card P.BlockIndex) (g.w₀ + P.T₂ + P.l₂) := by
  rw [Fintype.card_prod, card_binary_vectors, Fintype.card_fin, h.scale2.W₀, ← pow_add, add_assoc]
  rfl

end AuxiliaryTheory.SignedSumProduct.Choice
