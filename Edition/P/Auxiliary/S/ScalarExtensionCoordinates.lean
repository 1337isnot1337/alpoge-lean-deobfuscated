/- Reading edition
Defines coordinate maps, injection through a field basis and retraction for
scalar-extended vectors, proving additivity, matrix compatibility, that retraction inverts
injection, and a membership criterion via all projections.
-/

module

public import P.Auxiliary.B.BlockMatrixDimensionInvariance

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n]
  [DecidableEq n]

def coord2 (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem coord_tmul (l : K' →ₗ[K] K) (a : K') (w : W) : coord2 l (a ⊗ₜ[K] w) = l a • w := by
  simp [coord2]

theorem coord_smul (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    coord2 l (c • y) = coord2 (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w => simp [TensorProduct.smul_tmul']
  | add y y' hy hy' => simp [smul_add, hy, hy']

def one2 (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F)
    (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def tripleForm (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K :=
  b.coord l ∘ₗ π.restrictScalars K

def ret (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => coord2 (tripleForm b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem coord_form_apply (l : n) (a : K') : tripleForm b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem injective_reindexed_block_mulVec (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i; simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem inj_zero : inj K' b (0 : ι × n → W) = 0 := by
  funext i; simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem ret_add (y y' : ι → K' ⊗[K] W) : ret b π (y + y') = ret b π y + ret b π y' := by
  funext p; simp [ret]

omit [Fintype n] [DecidableEq n] in
theorem ret_zero : ret b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p; simp [ret]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem inj_eq_sum_smul_one (x : ι × n → W) :
    inj K' b x = ∑ l, algebraMap F K' (b l) • one2 (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, one2, Finset.sum_apply, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

def injMatrix (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem inj_matrix_action_one [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    act2 (K' ⊗[K] W) ((injMatrix b ι).map (algebraMap F K')) (one2 K' x) = inj K' b x := by
  funext i
  simp [arithmeticAction_apply, inj, one2, injMatrix, Fintype.sum_prod_type, apply_ite, ite_smul,
    TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

omit [DecidableEq n] in
theorem sum_basis_tmul_repr_smul (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
    IsScalarTower.algebraMap_apply K F K']

theorem inj_restrict_matrix_action [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (act2 W (restrictMatrix b t) x) = act2 (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, arithmeticAction_apply, TensorProduct.tmul_sum, Matrix.map_apply, Finset.smul_sum,
    TensorProduct.smul_tmul', smul_eq_mul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [restrict_matrix_apply, sum_basis_tmul_repr_smul, Fintype.sum_prod_type]

theorem coord_algebra_map_smul (s : F) (y : K' ⊗[K] W) (l : n) :
    coord2 (tripleForm b π l) (algebraMap F K' s • y) =
      ∑ m, Algebra.leftMulMatrix b s l m • coord2 (tripleForm b π m) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    simp [TensorProduct.smul_tmul', ← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec, dotProduct,
      Finset.sum_smul, smul_smul]
  | add y y' hy hy' => simp only [smul_add, map_add, hy, hy', Finset.sum_add_distrib]

theorem ret_matrix_action [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    ret b π (act2 (K' ⊗[K] W) (t.map (algebraMap F K')) y) = act2 W (restrictMatrix b t) (ret b π y) := by
  funext p
  simp only [ret, arithmeticAction_apply, map_sum, Matrix.map_apply, coord_algebra_map_smul, Fintype.sum_prod_type]
  rfl

theorem ret_inj (h : π 1 = 1) (x : ι × n → W) : ret b π (inj K' b x) = x := by
  funext p
  simp [ret, inj, Algebra.algebraMap_eq_smul_one, h, Finsupp.single_apply]

theorem exists_linear_map_one (F K' : Type) [Field F] [Field K'] [Algebra F K'] :
    ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F one_ne_zero

omit [DecidableEq n] in
theorem eventually_basis_reconstruction {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) :
    ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] coord2 (tripleForm b (c.coord j) l) y = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    refine eventually_atTop.2 ⟨(c.repr a).support, fun s hs => ?_⟩
    simp only [coord_tmul, coord_form_apply, sum_basis_tmul_repr_smul, TensorProduct.smul_tmul', smul_eq_mul,
      ← TensorProduct.sum_tmul, Module.Basis.coord_apply]
    conv_rhs => rw [← c.linearCombination_repr a,
      Finsupp.linearCombination_apply_of_mem_supported F ((Finsupp.mem_supported F _).2 hs)]
    simp [Algebra.smul_def, mul_comm]
  | add y y' hy hy' =>
    filter_upwards [hy, hy'] with s h h'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, h, h']

omit [DecidableEq n] in
theorem mem_of_forall_inj_ret_mem [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (ret b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => eventually_basis_reconstruction b c (y i)).exists
  convert S.sum_mem fun j (_ : j ∈ s) => S.smul_mem (c j) (h (c.coord j))
  funext i
  simpa [inj, ret] using (hs i).symm

end AuxiliaryTheory.ScalarExtension
