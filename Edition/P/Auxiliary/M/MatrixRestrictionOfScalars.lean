/- Reading edition
Represents matrices over field extensions by blocks of multiplication matrices and
establishes dimension identities under reindexing, basis changes and further field
extensions.
-/

module

public import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem matrixAction_blockDiagonal {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => matrixAction W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = matrixAction W t fun i => x (i, j) := by
  funext k
  simp [matrixAction_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem map_stack_block_diagonal {M : SubmoduleModel.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.stack A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.stack fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_pi2.2 fun j => ⟨_, mem_pi2.1 hx j, (matrixAction_blockDiagonal t x j).symm⟩
  · choose x hx e using fun j => mem_map2.1 (mem_pi2.1 hy j)
    exact ⟨fun p => x p.2 p.1, mem_pi2.2 hx, funext fun p =>
      (congrFun (matrixAction_blockDiagonal t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem map_stack_kronecker_identity_le {M : SubmoduleModel.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.stack fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.stack fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_pi2.2 fun j' => ?_
  have e : (fun i => matrixAction M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [matrixAction_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (mem_pi2.1 hx j)

theorem stack_map_kronecker {M : SubmoduleModel.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.stack fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.stack fun _ : J' => A := by
  refine le_antisymm (map_stack_kronecker_identity_le P A) ?_
  rw [← Sub.map_one2 (Sub.stack fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← map_map2]
  exact map_mono2 _ (map_stack_kronecker_identity_le Q A)

omit [Fintype κ] [Fintype J] in
theorem selection_matrix_mul (f : κ → ι) (t : Matrix ι J R) : selectionMatrix R f * t = t.submatrix f id := coordinateMatrix_mul f t

omit [Fintype ι] [Fintype J] in
theorem mul_selection_matrix_equiv (t : Matrix J κ R) (e : κ ≃ ι) : t * selectionMatrix R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [selectionMatrix]
  · simp [selectionMatrix, ← e.symm_apply_eq, h.symm]

theorem dim_map_of_left_inverse {M : FiniteRankModel.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : relativeDimension (A.map t : M.Sub κ) = relativeDimension A := by
  rw [dim_eq_map_add_ker t A, comap_bot_of_leftInverse h, inf_bot_eq, dim_bot, add_zero]

theorem dim_map_selection_equiv {M : FiniteRankModel.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : relativeDimension (A.map (selectionMatrix R e) : M.Sub κ) = relativeDimension A := by
  classical
  refine dim_map_of_left_inverse (s := selectionMatrix R e.symm) ?_ A
  rw [selection_mul_selection, e.self_comp_symm, selection_id]
end Blocks

section RestrictionOfScalars
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def restrictMatrix (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem restrict_matrix_apply (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    restrictMatrix b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem restrict_matrix_algebra_map (b : Module.Basis n K F) (t : Matrix κ ι K) :
    restrictMatrix b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [restrictMatrix, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : FiniteRankModel.{u} K}

theorem restrict_matrix_change_basis [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    restrictMatrix c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * restrictMatrix c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [restrictMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem dim_map_restrict_matrix_basis_indep (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    relativeDimension (M := M) ((Sub.stack fun _ : m => A).map (restrictMatrix c t)) = relativeDimension (M := M) ((Sub.stack fun _ : m' => A).map (restrictMatrix c' t)) := by
  classical
  rw [restrict_matrix_change_basis c c', ← map_map2, ← map_map2, stack_map_kronecker (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine dim_map_of_left_inverse (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem dim_map_restrict_matrix_tower [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    relativeDimension (M := M) ((Sub.stack fun _ : n × m => A).map (restrictMatrix (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * relativeDimension (M := M) ((Sub.stack fun _ : n => A).map (restrictMatrix b t)) := by
  have hA : (Sub.stack fun _ : n × m => A).map (selectionMatrix K (Equiv.prodAssoc ι n m)) =
      Sub.stack fun _ : m => Sub.stack fun _ : n => A := by
    refine Sub.ext fun y => mem_map_reindex.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_pi2.2 fun j => mem_pi2.2 fun l => mem_pi2.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, mem_pi2.2 fun p => mem_pi2.1 (mem_pi2.1 hy p.2) p.1, rfl⟩
  have ht : selectionMatrix K (Equiv.prodAssoc κ n m) * restrictMatrix (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => restrictMatrix b t) * selectionMatrix K (Equiv.prodAssoc ι n m) := by
    rw [selection_matrix_mul, mul_selection_matrix_equiv]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [restrictMatrix, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← dim_map_selection_equiv (Equiv.prodAssoc κ n m), map_map2, ht, ← map_map2, hA, map_stack_block_diagonal, dim_prod]
  simp

theorem card_mul_dim_restrict_matrix_embed (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * relativeDimension (M := M) ((Sub.stack fun _ : m => A).map (restrictMatrix c (t.map φ))) =
      Fintype.card m * relativeDimension (M := M) ((Sub.stack fun _ : n => A).map (restrictMatrix b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [dim_map_restrict_matrix_basis_indep c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (dim_map_restrict_matrix_tower b d t A)

theorem map_stack_restrict_matrix_eq_iSup (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.stack fun _ : n => Sub.stack U).map (restrictMatrix b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.mapVector (fun r => restrictMatrix b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.stack fun p : ι × n => U p.1).map (selectionMatrix K (Equiv.prodAssoc Unit ι n)) =
      Sub.stack fun _ : n => Sub.stack U := by
    refine Sub.ext fun y => mem_map_reindex.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_pi2.2 fun l => mem_pi2.2 fun i => mem_pi2.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, mem_pi2.2 fun p => mem_pi2.1 (mem_pi2.1 hy p.2) p.1, rfl⟩
  rw [iSup_scaled_eq_map, ← hU, map_map2, mul_selection_matrix_equiv]
  rfl
end RestrictionOfScalars

end AuxiliaryTheory.ScalarExtension
