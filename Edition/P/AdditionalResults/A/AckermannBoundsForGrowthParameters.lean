/- Reading edition
Bounds a class of functions by nested Ackermann values and controls auxiliary products and
powers using levels seven and eight of the Ackermann hierarchy.
-/

import P.AdditionalResults.D.DynamicalHeightReductionFramework
import P.AdditionalResults.A.AckermannDominationOfTowerBounds
set_option autoImplicit false

namespace AckermannBounds2.Z
open MvPolynomial hiding funext
open BoundContext ArithmeticBackground DerivationHeights DerivationHeights.Y SupplementaryConsequences SupplementaryConsequences.C ValuationHeights3 ValuationHeights3.Z Matrix
open Module (finrank)
attribute [local irreducible] slotDegree

theorem function_le_nested_ack {i c : ℕ} {f : ℕ → ℕ} (b : Control i c f) (h : c ≤ 65536) (x : ℕ) : f x ≤ ack (i + 1) (ack 6 x) :=
  ((b x).trans (iterate_ack_le_ack_succ3 _ _ _)).trans (ack_mono_right _ (((Nat.add_le_add_left h x).trans (exponent_le_slotDegree 0 _)).trans (tower_le_ack_six2 0 x)))
theorem le_growth_parameter (k : ℕ) : k ≤ level2 k := iterate_W_mono (Nat.zero_le _) le_rfl
theorem auxiliary_bound_le {k : ℕ} (h : 2 ≤ k) : (T 50 k * level2 k + 2) * W (level2 k) ≤ ack 7 k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have l : n + 2 ≤ level2 (n + 2) := iterate_W_mono (Nat.zero_le _) le_rfl
  have b : Control 5 _ fun x => T 3 (W (level2 x)) := (isLinearApproach_tower (by omega) 3).comp (Control.comp (c := 17) (f := W) (fun x => (isLinearApproach_W x).trans
    (Monotone.le_iterate_of_le (ack_mono_right 5) (fun y => ack_mono_left y (by omega)) 17 x)) (isLinearApproach_W.iterate_le_dominating_scale (by omega) 110))
  rw [ack_succ_succ, ack_succ_succ]
  exact ((boostedConfig 3 0 (.mul (.add (.mul (.pairSub (le_tower3 0 (HasLocalSubmoduleApproximation 50 l))) (.pairSub (le_tower3 0 (self_le_W _)))) .discriminant_estimates_le_bound) (.pairSub (self_le_T 0 _)))).trans
    (function_le_nested_ack b (by omega) _)).trans (ack_mono_right _ (ack_mono_right _ (by have := add_lt_ack (6 + 1) n; omega)))
theorem ack_mul_pow_le {s δ n : ℕ} (h : 3 ≤ s) (d : δ ≤ s) (l : n ≤ W (s + ack 7 s)) : ack 7 s * δ ^ n ≤ ack 8 s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have a := (lt_ack_right 7 (m + 3)).le
  have w := (self_le_T 1 _).trans (self_le_W (T 1 (ack 7 (m + 3))))
  replace l := l.trans (monotone_W (boostedConfig 1 0 (.add (.pairSub (le_tower3 0 a)) (.pairSub (self_le_T 0 _))) le_rfl))
  refine ((boostedConfig 3 0 (.mul (.pairSub (le_tower3 0 w)) (.pow (.pairSub (le_tower3 0 (d.trans (a.trans w)))) (.pairSub (le_tower3 0 l))))).trans
    (function_le_nested_ack ((isLinearApproach_tower (by omega) 3).comp (isLinearApproach_W.comp (isLinearApproach_tower (by omega) 1))) (by omega) _)).trans ?_
  rw [ack_succ_succ 7, ack_succ_succ 7, ack_succ_succ 7]
  exact ack_le_ack (by omega) (ack_le_ack (by omega) (ack_mono_right _ (by have := add_lt_ack (7 + 1) m; omega)))

end AckermannBounds2.Z
