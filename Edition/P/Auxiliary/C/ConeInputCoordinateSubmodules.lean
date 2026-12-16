/- Reading edition
Describes membership in block sums, projections, and coordinate products by computing the
actions of permutation, projection, inclusion, and selection matrices.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxioms

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace SubmoduleReindexing
variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem matrixAction_apply (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : matrixAction A.M.W t x k = ∑ i, t k i • x i := rfl

theorem mem_map2 (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (SubmoduleModel.Sub.map t S).1 ↔ ∃ y ∈ S.1, matrixAction A.M.W t y = x := Submodule.mem_map

theorem mem_comap2 (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (SubmoduleModel.Sub.comap2 t S).1 ↔ matrixAction A.M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_blockSum (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (blockSum2 S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem mem_pi2 {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  Submodule.mem_iInf _

theorem mem_bot2 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem mem_inf2 (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem matrixAction_permMatrix (e : ι ≃ κ) (x : ι → A.M.W) : matrixAction A.M.W (equivMatrix ℚ e) x = fun k => x (e.symm k) := by
  ext k
  rw [matrixAction_apply, Finset.sum_eq_single (e.symm k)]
  · simp [equivMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by simp [← h])
    simp [equivMatrix, this]
  · simp

theorem matrixAction_fstProjection (x : ι ⊕ κ → A.M.W) : matrixAction A.M.W (intMatrixCast ℚ (projLeft ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [matrixAction_apply, projLeft, apply_ite (Int.cast (R := ℚ))]

omit [Fintype ι] in
theorem matrixAction_sndInclusion (x : κ → A.M.W) : matrixAction A.M.W (intMatrixCast ℚ (inclRight ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  ext (i | k) <;> simp [matrixAction_apply, inclRight, apply_ite (Int.cast (R := ℚ))]

theorem mem_reindex (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (reindexSub e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [mem_map2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [matrixAction_permMatrix] using hy
  · intro h
    exact ⟨_, h, by simp [matrixAction_permMatrix]⟩

theorem mem_fstProjection (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (leftProjectionImage S).1 ↔
    ∃ z, Sum.elim x z ∈ S.1 := by
  rw [mem_map2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    ext (i | k) <;> simp [matrixAction_fstProjection]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by simp [matrixAction_fstProjection]⟩

theorem mem_flat (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  rw [mem_comap2, matrixAction_sndInclusion]

open Classical in
theorem matrixAction_coordinateRow (j : ι) (x : ι → A.M.W) :
    matrixAction A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  ext u
  change ∑ i, (if i = j then (1 : ℚ) else 0) • x i = x j
  simp

theorem productSub_eq_perm_stack (U : ι → A.M.Sub Unit) : LocalModels.productSub U =
    reindexSub (Equiv.uniqueProd ι Unit) (SubmoduleModel.Sub.stack U) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun j x hx => ?_)
  · rw [mem_reindex, mem_pi2]
    intro j
    have := (mem_comap2 _ _ _).1 ((iInf_le _ j : LocalModels.productSub U ≤ _) hx)
    rwa [matrixAction_coordinateRow] at this
  · rw [mem_reindex, mem_pi2] at hx
    refine (mem_comap2 _ _ _).2 ?_
    rw [matrixAction_coordinateRow]
    exact hx j

theorem mem_productSub_iff (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (LocalModels.productSub U).1 ↔
    ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [productSub_eq_perm_stack, mem_reindex, mem_pi2]
  rfl

end SubmoduleReindexing
end ArithmeticModel
end AuxiliaryTheory
