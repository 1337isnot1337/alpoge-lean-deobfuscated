/- Reading edition
Chooses an entry of maximal local absolute value and applies permutations and triangular
elimination matrices to split off a scalar block while preserving local integrality.
-/

import P.Arithmetic.L.LocalMatrixIndexReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix
open scoped Classical

namespace EliminationStatement

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem matrix_mul_entry_le_one {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem isLocallyUnimodular_mul {U V : Matrix (Fin n) (Fin n) F} (hU : IsLocallyUnimodular w U)
    (hV : IsLocallyUnimodular w V) : IsLocallyUnimodular w (U * V) :=
  ⟨matrix_mul_entry_le_one w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem isLocallyUnimodular_perm (σ : Equiv.Perm (Fin n)) :
    IsLocallyUnimodular w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def firstColumnShear (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def elementaryMatrix (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem isLocallyUnimodular_firstColumnShear (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    IsLocallyUnimodular w (firstColumnShear c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [firstColumnShear, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [firstColumnShear]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [firstColumnShear, hij'.ne, hj]

theorem isLocallyUnimodular_firstRowShear (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    IsLocallyUnimodular w (elementaryMatrix c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [elementaryMatrix, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [elementaryMatrix]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [elementaryMatrix, hij'.ne', hi]

theorem isLocallyUnimodular_one : IsLocallyUnimodular w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem mul_div_le_one_of_le_pivot {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem shear_mul_eq_scalar_block_diagonal (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    firstColumnShear (fun i => -(C i 0 / C 0 0)) * C * elementaryMatrix (fun k => -(C 0 k / C 0 0)) =
      scalarBlockDiagonal (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, firstColumnShear, elementaryMatrix, scalarBlockDiagonal,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end EliminationStatement

open EliminationStatement in
theorem local_unimodular_block_reduction : EliminationStatement := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, isLocallyUnimodular_one w, isLocallyUnimodular_one w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [scalarBlockDiagonal, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with hSum14
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [hSum14, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have hCorner : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have hMaxCorner : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, hCorner]; exact hmax (σ i, τ k)
  have hLeOne : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := hCorner ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (hMaxCorner i k) (apply_nonneg w _)
  refine ⟨firstColumnShear (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * elementaryMatrix (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    isLocallyUnimodular_mul w (isLocallyUnimodular_firstColumnShear w _ fun i => hquot i 0) (isLocallyUnimodular_perm w σ),
    isLocallyUnimodular_mul w (isLocallyUnimodular_perm w τ) (isLocallyUnimodular_firstRowShear w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← shear_mul_eq_scalar_block_diagonal C hp, hSum14]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (hLeOne _ _) ?_)
    rw [map_neg_eq_map]
    exact mul_div_le_one_of_le_pivot w (hLeOne _ _) (hMaxCorner _ _)

end ArithmeticCore.FixedDegree2
