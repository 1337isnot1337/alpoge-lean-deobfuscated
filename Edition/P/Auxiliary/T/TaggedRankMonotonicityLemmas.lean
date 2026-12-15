/- Reading edition
Proves monotonicity of tagged matrix ranks under order-compatible row and column
transformations, reindexing and row appending, together with an exchange inequality for
stacked presentations.
-/

module

public import P.Auxiliary.O.OrderedMatrixRankRealizations
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.OrderedRankRealization

variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R)
  {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem val_prod_le_add {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (p : Matrix κ' κ ℚ) (q : Matrix ι ι' ℚ)
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i)
    (h : p * (m * q) = m') : r.N b' a' m' ≤ r.N b a m := by
  subst h; exact (r.row _ _ _ _ p hp).trans (r.col _ _ _ _ q hq)

theorem rank_le_of_ordered_selection {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (f : κ' → κ) (e : ι' → ι) (hb : ∀ k, b (f k) ≤ b' k)
    (ha : ∀ i, a' i ≤ a (e i)) (hm : ∀ k i, m' k i = m (f k) (e i)) :
    r.N b' a' m' ≤ r.N b a m := by
  refine val_prod_le_add r (coordinateMatrix ℚ f) (coordinateMatrix ℚ e)ᵀ (fun k' k h => ?_) (fun i i' h => ?_) ?_
  · obtain rfl : k = f k' := by simpa [coordinateMatrix] using h
    exact hb k'
  · obtain rfl : i = e i' := by simpa [coordinateMatrix] using h
    exact ha i'
  · rw [← Matrix.mul_assoc, coordinateMatrix_mul, ← transpose_transpose (m.submatrix f id), ← transpose_mul,
      coordinateMatrix_mul]
    ext; simp [hm]

theorem rank_congr_equiv {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (f : κ' ≃ κ) (e : ι' ≃ ι) (hb : ∀ k, b' k = b (f k))
    (ha : ∀ i, a' i = a (e i)) (hm : ∀ k i, m' k i = m (f k) (e i)) :
    r.N b' a' m' = r.N b a m :=
  le_antisymm (rank_le_of_ordered_selection r f e (fun k => (hb k).ge) (fun i => (ha i).le) hm)
    (rank_le_of_ordered_selection r f.symm e.symm (by simp [hb]) (by simp [ha]) (by simp [hm]))

theorem rank_le_from_rows (c : κ → R) (d : μ → R) (a : ι → C) (p : Matrix κ ι ℚ) (m : Matrix μ ι ℚ) :
    r.N c a p ≤ r.N (Sum.elim c d) a (fromRows p m) :=
  rank_le_of_ordered_selection r Sum.inl id (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => rfl

theorem stacked_rank_le_of_commuting_square {a : ι → C} {a' : ι' → C} {c : κ → R} {c' : κ' → R} (d : μ → R)
    {p : Matrix κ ι ℚ} {p' : Matrix κ' ι' ℚ} (m : Matrix μ ι' ℚ) (f : Matrix ι' ι ℚ)
    (g : Matrix κ' κ ℚ) (hf : ∀ i' i, f i' i ≠ 0 → a i ≤ a' i')
    (hg : ∀ k' k, g k' k ≠ 0 → c k ≤ c' k') (h : p' * f = g * p) :
    r.N (Sum.elim c d) a (fromRows p (m * f)) + r.N c' a' p' ≤
      r.N c a p + r.N (Sum.elim c' d) a' (fromRows p' m) := by
  classical
  calc _ ≤ r.N (Sum.elim (Sum.elim c d) c') (Sum.elim a a')
        (fromBlocks (fromRows p (m * f)) (fromRows 0 m) 0 p') := (r.block _ _ _ _ _ _ _).2
    _ ≤ r.N (Sum.elim c (Sum.elim c' d)) (Sum.elim a a') (fromBlocks p 0 0 (fromRows p' m)) :=
      val_prod_le_add r (fromBlocks (fromRows 1 0) (fromRows 0 (fromCols 0 1)) (-g) (fromCols 1 0))
        (fromBlocks 1 0 f 1) ?_ ?_ ?_
    _ = _ := (r.block _ _ _ _ _ _ 0).1
  · rintro ((k | u) | k') (k | k | u) h <;> simp_all [Matrix.one_apply]
  · rintro (i | i') (j | j') h <;> simp_all [Matrix.one_apply]
  · simp [fromBlocks_multiply, fromRows_mul, fromCols_mul_fromRows, h]
    ext (_ | _) <;> simp

end AuxiliaryTheory.PlanarValuation.OrderedRankRealization
