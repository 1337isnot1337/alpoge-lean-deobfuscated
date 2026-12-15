/- Reading edition
Proves block diagonal and Kronecker matrix identities for stacked subobjects, invariance
of dimension under left-invertible maps and reindexing, and change-of-basis formulas for
restricted scalar matrices.
-/

module

public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem arithmeticAction_blockDiagonal {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J]
    (t : Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => act2 W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) =
      act2 W t fun i => x (i, j) := by
  funext k
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_smul]

theorem map_stack_block_diagonal {M : SubmoduleModel.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.stack A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.stack fun j => (A j).map t := by
  ext y
  simp only [mem_map2, mem_pi2]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, (arithmeticAction_blockDiagonal t x j).symm⟩
  choose x hx hxy using h
  exact ⟨fun p => x p.2 p.1, hx, funext fun ⟨k, j⟩ =>
    (congrFun (arithmeticAction_blockDiagonal t _ j) k).trans (congrFun (hxy j) k)⟩

theorem map_stack_kronecker_identity_le {M : SubmoduleModel.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.stack fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.stack fun _ : J' => A := by
  refine map_le_iff_le_comap2.2 fun x hx => mem_comap2.2 (mem_pi2.2 fun j' => ?_)
  convert Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
    Submodule.smul_mem _ (P j' j) (mem_pi2.1 hx j) using 1
  funext k
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_smul, Finset.sum_apply]

theorem stack_map_kronecker {M : SubmoduleModel.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R}
    {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.stack fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.stack fun _ : J' => A := by
  refine le_antisymm (map_stack_kronecker_identity_le P A) ?_
  have := map_mono2 ((1 : Matrix ι ι R) ⊗ₖ P) (map_stack_kronecker_identity_le Q A)
  rwa [map_map2, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one,
    Sub.map_one2] at this

omit [Fintype κ] [Fintype J] in
theorem selection_matrix_mul (f : κ → ι) (t : Matrix ι J R) : selectionMatrix R f * t = t.submatrix f id := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k)] <;> simp +contextual [selectionMatrix]

omit [Fintype ι] [Fintype J] in
theorem mul_selection_matrix_equiv (t : Matrix J κ R) (e : κ ≃ ι) : t * selectionMatrix R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)] <;>
    simp +contextual [selectionMatrix, Equiv.eq_symm_apply, eq_comm]

theorem dim_map_of_left_inverse {M : FiniteRankModel.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : size2 (A.map t : M.Sub κ) = size2 A := by
  rw [dim_eq_map_add_ker t A, SubmoduleModel.Sub.comap_bot_of_leftInverse h, inf_bot_eq, dim_bot, add_zero]

theorem dim_map_selection_equiv {M : FiniteRankModel.{u} R} (e : κ ≃ ι) (A : M.Sub ι) :
    size2 (A.map (selectionMatrix R e) : M.Sub κ) = size2 A := by
  classical
  exact dim_map_of_left_inverse (s := selectionMatrix R e.symm) (by rw [selection_mul_selection, e.self_comp_symm, selection_id]) A
end Blocks

section Reindex
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι J J' : Type} [Fintype ι] [Fintype J] [Fintype J']

private theorem stack_reassoc_map_eq (B : J → J' → M.Sub ι) :
    (Sub.stack fun p : J' × J => B p.2 p.1).map (selectionMatrix R (Equiv.prodAssoc ι J' J)) =
      Sub.stack fun j => Sub.stack fun j' => B j j' := by
  ext y
  simp only [mem_map_reindex, mem_pi2]
  refine ⟨?_, fun h => ⟨y ∘ (Equiv.prodAssoc ι J' J).symm, fun p => h p.2 p.1, by funext; simp⟩⟩
  rintro ⟨x, hx, rfl⟩ j j'
  exact hx (j', j)
end Reindex

section weightedSimplex
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

def restrictMatrix (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem restrict_matrix_apply (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    restrictMatrix b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := by
  simp [restrictMatrix, Algebra.leftMulMatrix_eq_repr_mul]

theorem restrict_matrix_algebra_map (b : Module.Basis n K F) (t : Matrix κ ι K) :
    restrictMatrix b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hac : a = c <;>
    simp [restrict_matrix_apply, Matrix.blockDiagonal_apply, ← Algebra.smul_def, hac]

variable [Fintype ι] [Fintype κ] {M : FiniteRankModel.{u} K}

theorem restrict_matrix_change_basis [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E)
    (c' : Module.Basis m' K E) (t : Matrix κ ι E) :
    restrictMatrix c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * restrictMatrix c' t *
      ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  have key : ∀ x : E, Algebra.leftMulMatrix c x =
      c.toMatrix c' * Algebra.leftMulMatrix c' x * c'.toMatrix c := fun x => by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext ⟨k, a⟩ ⟨i, d⟩
  simp only [restrictMatrix, Matrix.of_apply, key]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

theorem dim_map_restrict_matrix_basis_indep (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E)
    (A : M.Sub ι) :
    size2 (M := M) ((Sub.stack fun _ : m => A).map (restrictMatrix c t)) =
      size2 (M := M) ((Sub.stack fun _ : m' => A).map (restrictMatrix c' t)) := by
  classical
  have h₁ := Module.Basis.toMatrix_mul_toMatrix_flip c' c
  rw [restrict_matrix_change_basis c c' t, ← map_map2, ← map_map2, stack_map_kronecker h₁,
    dim_map_of_left_inverse (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₁, Matrix.one_kronecker_one])]

theorem dim_map_restrict_matrix_tower [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F)
    (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    size2 (M := M) ((Sub.stack fun _ : n × m => A).map (restrictMatrix (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * size2 (M := M) ((Sub.stack fun _ : n => A).map (restrictMatrix b t)) := by
  have hRestrictMatrixEq : restrictMatrix (b.smulTower d) (t.map (algebraMap F E)) =
      selectionMatrix K (Equiv.prodAssoc κ n m).symm * Matrix.blockDiagonal (fun _ : m => restrictMatrix b t) *
        selectionMatrix K (Equiv.prodAssoc ι n m) := by
    rw [selection_matrix_mul, mul_selection_matrix_equiv]
    ext ⟨k, a, p⟩ ⟨i, a', p'⟩
    have hx : algebraMap F E (t k i) * (b a' • d p') = (t k i * b a') • d p' := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    by_cases hp : p = p' <;>
      simp [restrict_matrix_apply, Module.Basis.smulTower_repr, hx, Matrix.blockDiagonal_apply, hp]
  rw [hRestrictMatrixEq, ← map_map2, ← map_map2, dim_map_selection_equiv,
    stack_reassoc_map_eq (fun (_ : m) (_ : n) => A), map_stack_block_diagonal, dim_prod]
  simp

theorem card_mul_dim_restrict_matrix_embed (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * size2 (M := M) ((Sub.stack fun _ : m => A).map (restrictMatrix c (t.map φ))) =
      Fintype.card m * size2 (M := M) ((Sub.stack fun _ : n => A).map (restrictMatrix b t)) := by
  let _ : Algebra F E := φ.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Module.Finite K E := Module.Finite.of_basis c
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  rw [show t.map φ = t.map (algebraMap F E) from rfl, dim_map_restrict_matrix_basis_indep c (b.smulTower d),
    dim_map_restrict_matrix_tower, ← Module.finrank_eq_card_basis c,
    Module.finrank_eq_card_basis (b.smulTower d), Fintype.card_prod]
  push_cast
  ring

theorem map_stack_restrict_matrix_eq_iSup (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.stack fun _ : n => Sub.stack U).map (restrictMatrix b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.mapVector (fun r => restrictMatrix b t r p) (U p.1) : M.Sub (κ × n)) := by
  classical
  have hRestrictMatrixEq : restrictMatrix b (Matrix.of fun k (p : Unit × ι) => t k p.2) =
      (Matrix.of fun r (q : Unit × (ι × n)) => restrictMatrix b t r q.2) *
        selectionMatrix K (Equiv.prodAssoc Unit ι n).symm := by
    rw [mul_selection_matrix_equiv]
    ext ⟨k, a⟩ ⟨⟨u, i⟩, c⟩
    simp [restrictMatrix]
  rw [hRestrictMatrixEq, ← stack_reassoc_map_eq (M := M.toSubmoduleModel) fun (_ : n) => U, map_map2, Matrix.mul_assoc,
    selection_mul_selection, Equiv.self_comp_symm, selection_id, Matrix.mul_one]
  exact (FiniteRankModel.iSup_scaled_eq_map (restrictMatrix b t) fun p => U p.1).symm
end weightedSimplex

end AuxiliaryTheory.ScalarExtension
