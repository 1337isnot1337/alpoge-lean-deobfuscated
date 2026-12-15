/- Reading edition
Defines fine and coarse grid coordinates, bounds their transformed distances, and proves
that rounding fine boundary coordinates places them within one unit of their coarse
counterparts.
-/

module

public import P.Auxiliary.D.DiagonalLatticeBoxCoarsening

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion

namespace Construction10

variable {g κ h s : ℕ}

def fineCoordinates (e : GridEdge g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1
    else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def base_proof (e : Compatibility κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1
    else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def gradedFamily (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem mem_box_iff2 {p : ℤ × ℤ} :
    p ∈ gradedFamily κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ :=
  mem_Icc

theorem dist_le_of_mem_square {p q : ℤ × ℤ} (hp : p ∈ gradedFamily κ) (hq : q ∈ gradedFamily κ) :
    dist (stageFactor p) (stageFactor q) ≤ 4 * κ := by
  rw [mem_box_iff2] at hp hq
  exact (dist_stageFactor_le_of_coord_le (m := 4 * κ) (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans_eq
    (by simp)

theorem base_mem_square (e : Compatibility κ) : base_proof e ∈ gradedFamily κ := by
  obtain ⟨i, c, j⟩ := e
  have := j.isLt
  rw [mem_box_iff2]
  simp only [base_proof]
  split_ifs <;> omega

theorem dist_paired_base_eq (i : Fin 2) (j : Fin κ) :
    dist (stageFactor (base_proof (i, true, j))) (stageFactor (base_proof (i, false, j))) = κ := by
  have := j.isLt
  refine dist_stageFactor_eq_of_coord_eq ?_ ?_ <;> simp only [base_proof, ↓reduceIte, Bool.false_eq_true] <;>
    (try split_ifs) <;> rw [abs_eq (by positivity)] <;> omega

theorem box_fine_coordinates_mem_square (hs : s < h) (e : GridEdge (κ * h)) : box h s (fineCoordinates e) ∈ gradedFamily κ := by
  obtain ⟨i, a, b⟩ := e
  have ha : ((a : ℕ) : ℤ) ≤ κ * h := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb : ((b : ℕ) : ℤ) + 1 ≤ κ * h := by exact_mod_cast b.isLt
  have a0 := Int.natCast_nonneg (a : ℕ)
  have hBCastNonneg := Int.natCast_nonneg (b : ℕ)
  have lo : ∀ t : ℤ, -(4 * (κ * h : ℤ)) ≤ t → -(2 * κ : ℤ) ≤ boxCoord h s t := fun t ht =>
    le_boxCoord_of_mul_le (by omega) (by linarith)
  have hi : ∀ t : ℤ, t ≤ 4 * (κ * h : ℤ) → boxCoord h s t ≤ 2 * κ := fun t ht =>
    boxCoord_le_of_le_mul hs (by linarith)
  rw [mem_box_iff2]
  simp only [box, fineCoordinates]
  split_ifs <;>
    exact ⟨⟨lo _ (by linarith), lo _ (by linarith)⟩, hi _ (by linarith), hi _ (by linarith)⟩

theorem abs_box_coordinate_sub_le_one (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |boxCoord h s t - m| ≤ 1 := by
  have := le_boxCoord_of_mul_le (s := s) (by omega) h₁
  have := boxCoord_le_of_le_mul hs (t := t) (m := m + 1) (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem dist_box_fine_base_le_one (hs : s < h) (e : Compatibility (κ * h)) :
    dist (stageFactor (box h s (fineCoordinates (boundaryEdge e)))) (stageFactor (base_proof (coarsenBoundary e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hq : ((j.divNat : ℕ) : ℤ) * h ≤ (j : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (j : ℕ) h
  have hr : ((j : ℕ) : ℤ) + 1 ≤ (j.divNat : ℕ) * h + h := by
    exact_mod_cast Nat.lt_div_mul_add (a := (j : ℕ)) (by omega : 0 < h)
  refine (dist_stageFactor_le_of_coord_le (m := 1) ?_ ?_).trans_eq Int.cast_one <;> cases c <;>
    simp only [box, fineCoordinates, boundaryEdge, base_proof, coarsenBoundary, Fin.val_last, Fin.val_zero, ↓reduceIte,
      Bool.false_eq_true] <;> (try split_ifs) <;> apply abs_box_coordinate_sub_le_one hs <;> push_cast <;>
    linarith

end Construction10

end TensorWordExpansion

end AuxiliaryTheory
