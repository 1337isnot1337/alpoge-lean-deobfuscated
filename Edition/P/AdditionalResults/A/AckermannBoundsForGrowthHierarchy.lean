/- Reading edition
Compares iterated exponentials and the recursive growth hierarchy A with Ackermann
functions to establish the required growth bounds.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.G.GrowthAndAlgebraicSizeMonotonicity
set_option autoImplicit false
open IntermediateField ArithmeticBackground SupportingFramework SupplementaryContext EffectiveAlgebra.Vojta
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace BoundConditions

namespace AckermannComparison
theorem ground_iterate_mono_count (m n x : ℕ) : (ack m)^[n] x ≤ ack (m + 1) (n + x) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', show n + 1 + x = n + x + 1 by omega, ack_succ_succ]
    exact ack_mono_right _ ih
theorem two_pow_le_ack_three4 (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]; omega
theorem slotDegree (k x : ℕ) : SupplementaryConsequences.slotDegree k x ≤ (ack 3)^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', SupplementaryConsequences.slotDegree_succ]; exact (two_pow_le_ack_three4 _).trans (ack_mono_right _ ih)
theorem ratio_scalar_descends (x : ℕ) : 70000 * x + 70000 ≤ (ack 3)^[20] x := by
  have h : ∀ k, 2 ^ k * (x + 1) ≤ (ack 3)^[k] x + 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ack_mono_left ((ack 3)^[k] x) (show 2 ≤ 3 by omega)
      simp only [ack_two] at a
      rw [Function.iterate_succ_apply', pow_succ, mul_right_comm]; omega
  have := h 20
  omega
theorem reduction_main (j x : ℕ) : A j x ≤ ack (j + 4) (70000 * x + 70000) := by
  induction j generalizing x with
  | zero => rw [A_zero, SupplementaryConsequences.T]; exact (slotDegree _ _).trans ((ground_iterate_mono_count 3 _ _).trans (ack_mono_right _ (by omega)))
  | succ j ih =>
    have s : ∀ y, A j y ≤ (ack (j + 4))^[21] y := fun y => by
      rw [Function.iterate_succ_apply']
      exact (ih y).trans (ack_mono_right _ ((ratio_scalar_descends y).trans
        (Monotone.iterate_le_of_le (ack_mono_right 3) (fun z => ack_mono_left z (by omega)) 20 y)))
    have t := Monotone.iterate_le_of_le (monotone_A j) s (x + 99) x
    rw [← Function.iterate_mul] at t
    rw [A_succ_eq_iterate]
    exact t.trans ((ground_iterate_mono_count _ _ _).trans (ack_mono_right _ (by omega)))
theorem linear_bound_le_ack_five_or_eq_zero (y : ℕ) : 70000 * (y + 1) + 70000 ≤ ack 5 y ∨ y = 0 := by
  rcases y with _ | y
  · exact .inr rfl
  refine .inl ((ratio_scalar_descends _).trans ((ground_iterate_mono_count 3 _ _).trans ?_))
  rw [ack_succ_succ 4 y]
  refine ack_mono_right _ ?_
  have h : ∀ z, 22 + z ≤ ack 5 z := fun z => by
    induction z with
    | zero =>
      have a : ack 5 0 = ack 3 (ack 3 1) := by rw [ack_succ_zero, ack_succ_succ, ack_succ_zero]
      rw [a, ack_three 1, ack_three]; norm_num
    | succ z ih => have := ack_strictMono_right 5 (show z < z + 1 by omega); omega
  have : 22 + y ≤ ack (4 + 1) y := h y
  omega
end AckermannComparison
theorem growth_bounds : GrowthHierarchyBounds := by
  refine ⟨fun _ _ _ _ => aLeM, fun j x => tower_le_A j, fun j _ _ _ => ground_iterate_mono_count j, fun j x h => (AckermannComparison.reduction_main j x).trans ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [ack_succ_succ (j + 4) y]
  exact ack_mono_right _ (((AckermannComparison.linear_bound_le_ack_five_or_eq_zero y).resolve_right (by omega)).trans (ack_mono_left y (by omega)))
end BoundConditions
