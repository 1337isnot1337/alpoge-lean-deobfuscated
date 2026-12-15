/- Reading edition
Defines an extended nonnegative relative measure on a lattice with additivity and
strictness. Derives monotonicity, the triangle inequality, modular sup and inf bounds, and
subadditivity over finite sups and infs.
-/

module

public import Mathlib

@[expose] public section

open Finset OrderDual
open scoped ENNReal
namespace AuxiliaryTheory.PlanarValuation.SubmoduleEstimates

structure RelativeMeasure (L : Type*) [Lattice L] where
  rel : L → L → ℝ≥0∞
  of_le : ∀ {A B}, A ≤ B → rel A B = 0
  inf : ∀ A B, rel A (A ⊓ B) = rel A B
  sup : ∀ A B, rel (A ⊔ B) B = rel A B
  add : ∀ {A B C}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  strict : ∀ {A B}, rel A B = 0 → A ≤ B

namespace RelativeMeasure
variable {L : Type*} [Lattice L] (M : RelativeMeasure L)

def dualValuation : RelativeMeasure Lᵒᵈ where
  rel A B := M.rel (ofDual B) (ofDual A)
  of_le h := M.of_le h
  inf A B := (congrArg (M.rel · _) (sup_comm (ofDual A) (ofDual B))).trans (M.sup _ _)
  sup A B := (congrArg (M.rel _) (inf_comm (ofDual A) (ofDual B))).trans (M.inf _ _)
  add h h' := (M.add (A := ofDual _) h' h).trans (add_comm _ _)
  strict h := M.strict h

theorem mono_left2 {A A' : L} (h : A ≤ A') (B : L) : M.rel A B ≤ M.rel A' B := by
  rw [← M.sup A B, ← M.sup A' B, M.add le_sup_right (sup_le_sup_right h B)]; exact le_add_self

theorem antitone_right (A : L) {B B' : L} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.inf A B, ← M.inf A B', M.add (inf_le_inf_left A h) inf_le_left]; exact le_self_add

theorem mono {A A' B B' : L} (h : A ≤ A') (h' : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.mono_left2 h B).trans (M.antitone_right A' h')

theorem triangle3 (A B C : L) : M.rel A C ≤ M.rel A B + M.rel B C :=
  (M.mono le_sup_left inf_le_right).trans_eq <| by
    rw [M.add (A := A ⊔ B) inf_le_left le_sup_right, M.sup A B, M.inf B C]

theorem sup_left_eq_of_le (A : L) {B C : L} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← M.sup (A ⊔ B) C, ← M.sup A C, sup_assoc, sup_eq_right.mpr h]

theorem inf_right_eq_of_le {A S : L} (h : A ≤ S) (C : L) : M.rel A (C ⊓ S) = M.rel A C := by
  rw [← M.inf A (C ⊓ S), ← M.inf A C, inf_comm C S, ← inf_assoc, inf_eq_left.mpr h]

theorem le_sup_of_rel_sup_le {A B C : L} (h : M.rel (A ⊔ B) C ≤ M.rel B C)
    (hfin : M.rel B C ≠ ∞) : A ≤ B ⊔ C := by
  rw [← M.sup (A ⊔ B) C, ← M.sup B C, M.add le_sup_right (sup_le_sup_right le_sup_right C)] at h
  rw [← M.sup B C] at hfin
  exact le_sup_left.trans (le_sup_left.trans
    (M.strict (le_zero_iff.1 (ENNReal.le_of_add_le_add_right hfin (h.trans_eq (zero_add _).symm)))))

theorem le_of_forall_pos_rel_le {A B : L} (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

variable [IsModularLattice L]

theorem split {A B : L} (h : B ≤ A) (X : L) :
    M.rel (A ⊔ X) (B ⊔ X) + M.rel (A ⊓ X) (B ⊓ X) = M.rel A B := by
  have e : (A ⊓ X) ⊓ (B ⊓ X) = (A ⊓ X) ⊓ B := le_antisymm (inf_le_inf_left _ inf_le_left)
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
  rw [M.sup_left_eq_of_le A (le_sup_right : X ≤ B ⊔ X), ← M.inf A (B ⊔ X), inf_comm A (B ⊔ X),
    sup_inf_assoc_of_le X h, inf_comm X A, ← M.inf (A ⊓ X) (B ⊓ X), e, M.inf,
    ← M.sup (A ⊓ X) B, sup_comm (A ⊓ X) B]
  exact (M.add le_sup_left (sup_le h inf_le_left)).symm

theorem rel_inf_right_le (A B X : L) : M.rel (A ⊓ X) (B ⊓ X) ≤ M.rel A B := by
  refine (M.antitone_right _ (inf_le_inf_right X (inf_le_right : A ⊓ B ≤ B))).trans ?_
  rw [← M.inf A B, ← M.split inf_le_left X]; exact le_add_self

private theorem rel_sup_add_rel_inf_eq_of_le {A B A' B' : L} (h : B ≤ A) (h' : B' ≤ A') :
    M.rel (A ⊔ A') (B ⊔ B') + M.rel (A ⊓ A') (B ⊓ B') = M.rel A B + M.rel A' B' := by
  rw [M.add (sup_le_sup_right h B') (sup_le_sup_left h' A),
    M.add (inf_le_inf_right B' h) (inf_le_inf_left A h'), ← M.split h B', ← M.split h' A,
    sup_comm A' A, sup_comm B' A, inf_comm A' A, inf_comm B' A]
  ring

theorem rel_sup_add_rel_inf_le (A B A' B' : L) :
    M.rel (A ⊔ A') (B ⊔ B') + M.rel (A ⊓ A') (B ⊓ B') ≤ M.rel A B + M.rel A' B' := by
  have := M.rel_sup_add_rel_inf_eq_of_le (le_sup_right : B ≤ A ⊔ B) (le_sup_right : B' ≤ A' ⊔ B')
  rw [M.sup, M.sup] at this
  exact this ▸ add_le_add (M.mono_left2 (sup_le_sup le_sup_left le_sup_left) _)
    (M.mono_left2 (inf_le_inf le_sup_left le_sup_left) _)

theorem rel_sup_le_add3 (A B A' B' : L) : M.rel (A ⊔ A') (B ⊔ B') ≤ M.rel A B + M.rel A' B' :=
  le_self_add.trans (M.rel_sup_add_rel_inf_le A B A' B')

theorem rel_inf_le_add2 (A B A' B' : L) : M.rel (A ⊓ A') (B ⊓ B') ≤ M.rel A B + M.rel A' B' :=
  le_add_self.trans (M.rel_sup_add_rel_inf_le A B A' B')

theorem rel_sup_left_le (A A' B : L) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  simpa using M.rel_sup_le_add3 A B A' B

theorem rel_inf_right_le_add (A B B' : L) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  simpa using M.rel_inf_le_add2 A B A B'

theorem rel_finset_sup_le_sum [OrderBot L] {J : Type*} (s : Finset J) (A : J → L) (B : L) :
    M.rel (s.sup A) B ≤ ∑ j ∈ s, M.rel (A j) B := by
  induction s using Finset.cons_induction with
  | empty => exact (M.of_le bot_le).le
  | cons j s hj ih =>
    rw [Finset.sup_cons, Finset.sum_cons]; exact (M.rel_sup_left_le _ _ _).trans (by gcongr)

theorem rel_finset_inf_le_sum [OrderTop L] {J : Type*} (s : Finset J) (A : L) (B : J → L) :
    M.rel A (s.inf B) ≤ ∑ j ∈ s, M.rel A (B j) :=
  M.dualValuation.rel_finset_sup_le_sum s B A

theorem rel_sup_restrict_to_inf {A S B U K : L} (hA : A ≤ S ⊔ B) (hU : U ≤ S) (hB : B ≤ K) :
    M.rel A (U ⊔ K) = M.rel A (U ⊔ B ⊔ (S ⊓ K ⊔ B)) := by
  rw [← M.inf_right_eq_of_le hA (U ⊔ K), sup_inf_assoc_of_le K (hU.trans le_sup_left),
    inf_comm K, sup_comm S B, sup_inf_assoc_of_le S hB]
  simp only [sup_assoc, sup_comm, sup_left_comm, sup_left_idem]

theorem rel_eq_rel_sup_of_inf_le {A C S B : L} (hA : A ≤ S) (hC : C ≤ S) (hB : B ⊓ S ≤ C) :
    M.rel A C = M.rel (A ⊔ B) (C ⊔ B) := by
  rw [M.sup_left_eq_of_le A (le_sup_right : B ≤ C ⊔ B), ← M.inf_right_eq_of_le hA (C ⊔ B),
    sup_inf_assoc_of_le B hC, sup_eq_left.mpr hB]

end RelativeMeasure
end AuxiliaryTheory.PlanarValuation.SubmoduleEstimates
