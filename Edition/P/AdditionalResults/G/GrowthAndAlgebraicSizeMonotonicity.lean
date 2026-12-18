/- Reading edition
Proves monotonicity and iteration bounds for A, extends bounded polynomial relations to
larger bounds, and characterizes membership in relative algebraic closures.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.E.EffectiveAlgebraicBoundStatements
set_option autoImplicit false
open IntermediateField ArithmeticBackground SupportingFramework SupplementaryContext EffectiveAlgebra.Vojta
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace BoundConditions

theorem A_zero (x : ℕ) : A 0 x = SupplementaryConsequences.T 99 x := by with_unfolding_all exact congrFun (rfl : A 0 = fun x => SupplementaryConsequences.T 99 x) x
theorem A_succ_eq_iterate (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := by
  with_unfolding_all exact congrFun (rfl : A (j + 1) = fun x => (A j)^[x + 99] x) x
theorem iterate_le_iterate_of_monotone_inflationary {G : ℕ → ℕ} (m : Monotone G) (l : ∀ x, x ≤ G x) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : G^[a] x ≤ G^[b] y :=
  (m.iterate a h').trans (Function.monotone_iterate_of_id_le (fun x => l x) h y)
theorem monotone_and_le_A (j : ℕ) : Monotone (A j) ∧ ∀ x, x ≤ A j x := by
  induction j with
  | zero => exact ⟨fun _ _ h => by rw [A_zero, A_zero]; exact SupplementaryConsequences.T_mono le_rfl h, fun x => by rw [A_zero]; exact SupplementaryConsequences.self_le_T 99 x⟩
  | succ j ih => exact ⟨fun _ _ h => by rw [A_succ_eq_iterate, A_succ_eq_iterate]; exact iterate_le_iterate_of_monotone_inflationary ih.1 ih.2 (Nat.add_le_add_right h _) h,
      fun x => by rw [A_succ_eq_iterate]; exact iterate_le_iterate_of_monotone_inflationary ih.1 ih.2 (Nat.zero_le _) le_rfl⟩
theorem monotone_A (j : ℕ) : Monotone (A j) := (monotone_and_le_A j).1
theorem le_ack_iterate2 (j x : ℕ) : x ≤ A j x := (monotone_and_le_A j).2 x
theorem iterate_A_le_iterate_A (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := iterate_le_iterate_of_monotone_inflationary (monotone_A j) (le_ack_iterate2 j) h h'
theorem ground_le_iterated_scale (j a x : ℕ) : x ≤ (A j)^[a] x := iterate_A_le_iterate_A j (Nat.zero_le a) le_rfl
theorem ground_iterate_mono_count (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y :=
  (iterate_A_le_iterate_A j h h').trans_eq (A_succ_eq_iterate j y).symm
theorem aLeM {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' :=
  (monotone_A j h').trans (monotone_nat_of_le_succ (f := fun j => A j x') (fun j => ground_iterate_mono_count j (n := 1) (by omega) le_rfl) h)
theorem tower_le_A {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : SupplementaryConsequences.T k x ≤ A j y :=
  ((SupplementaryConsequences.T_mono h h').trans_eq (A_zero y).symm).trans (aLeM (Nat.zero_le j) le_rfl)
theorem iterate_mono_index2 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := by
  induction a with
  | zero => exact h'
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact aLeM h ih
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := by
  rw [Function.iterate_succ_apply']; exact aLeM e h
theorem A_comp_A_le_succ {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (ground_iterate_mono_count j (by omega) le_rfl)
theorem A_triple_comp_le {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (ground_iterate_mono_count j (by omega) le_rfl)
theorem iterate_le_A_one_of_large (j x : ℕ) : x + 65536 ≤ A j x := tower_le_A (k := 0) (x := x) j
theorem le_A_of_tower_bound {a x : ℕ} (j k : ℕ) (h : SupplementaryConsequences.Le k (SupplementaryConsequences.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x :=
  (SupplementaryConsequences.boostedConfig (n := k) k 0 h).trans (tower_le_A j)

variable {g g' : ℕ}
theorem bounded_mono13 {σ : Type} {P : MvPolynomial σ ℤ} (e : g ≤ g') (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans e, h.2.trans (Nat.pow_le_pow_right two_pos e)⟩
theorem exceptional_mono7 {σ K : Type} [CommRing K] {t : σ → K} (e : g ≤ g') : Exceptional2 g t → Exceptional2 g' t :=
  fun ⟨H, a, b, c⟩ => ⟨H, a, bounded_mono13 e b, c⟩
theorem IsExceptionalNumber.mono {a : AlgNumbers} (h : IsExceptionalNumber g a) (e : g ≤ g') : IsExceptionalNumber g' a := exceptional_mono7 e h
theorem IsExceptionalNumber.mem_hom_iff_intertwines {a : AlgNumbers} (h : IsExceptionalNumber g a) : a ∈ exceptionalField g := subset_adjoin _ _ h
theorem bounded_number_field_mono (e : g ≤ g') : exceptionalField g ≤ exceptionalField g' := adjoin.mono _ _ _ fun _ h => IsExceptionalNumber.mono h e
theorem BoundedAlgebraicPresentation.mono {Ω τ : Type} [Field Ω] [Fintype τ] {y : τ → Ω} {u : Ω} (h : BoundedAlgebraicPresentation y g u) (e : g ≤ g') : BoundedAlgebraicPresentation y g' u :=
  ⟨h.1.trans e, exceptional_mono7 e h.2⟩
theorem mem_relative_closure_iff_algebraic {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] {s : Set Ω} {u : Ω} : u ∈ relativeAlgebraicClosureOfSet s ↔ IsAlgebraic (adjoin AlgNumbers s) u :=
  mem_algebraicClosure_iff (F := adjoin AlgNumbers s)
section
end
end BoundConditions
