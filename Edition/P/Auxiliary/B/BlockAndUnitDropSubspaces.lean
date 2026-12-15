/- Reading edition
Introduces block subspaces indexed by a finite family and the unit-dropping reindexing,
proving lattice and matrix compatibility and dimension additivity, plus bounds and
dimension formulas for lifted subquotient subspaces.
-/

module

public import P.Auxiliary.D.DimensionTheoryConstructions
public import P.Auxiliary.R.RelativeSizeCalculusDimension
public import P.Auxiliary.D.DimensionUnderSelectionComap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace QuotientLift
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def kroneckerIdentity (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem kronecker_identity_action_apply {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ]
    (t : Matrix κ ι R) (x : ι × μ → W) (k : κ) (m : μ) :
    act2 W (kroneckerIdentity μ t) x (k, m) = act2 W t (fun i => x (i, m)) k := by
  classical
  simp [arithmeticAction_apply, kroneckerIdentity, Matrix.one_apply, Fintype.sum_prod_type, ite_smul]

section SignedDigitExpansion
variable {M N : SubmoduleModel.{u} R}
def matrixBlock (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.stack Y).comap2 (selectionMatrix R fun p : ι × J => (p.1, (), p.2))

theorem mem_matrix_block_iff {Y : J → M.Sub ι} {x} :
    x ∈ (matrixBlock Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  Sub.mem_comap_reindex.trans Sub.mem_pi2

private theorem matrixBlock_eq_map (Y : J → M.Sub ι) :
    matrixBlock Y = (Sub.stack Y).map (selectionMatrix R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.map_eq_comap_of_inverse ((selection_mul_selection _ _).trans selection_id) ((selection_mul_selection _ _).trans selection_id) _).symm

theorem matrix_block_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : matrixBlock Y ≤ matrixBlock Z :=
  Sub.comap_mono2 _ (Sub.pi_mono2 h)

theorem matrix_block_inf (Y Z : J → M.Sub ι) : matrixBlock (fun j => Y j ⊓ Z j) = matrixBlock Y ⊓ matrixBlock Z := by
  simp only [matrixBlock, Sub.pi_inf, Sub.comap_inf2]

theorem matrix_block_sup (Y Z : J → M.Sub ι) : matrixBlock (fun j => Y j ⊔ Z j) = matrixBlock Y ⊔ matrixBlock Z := by
  simp only [matrixBlock_eq_map, Sub.pi_sup, Sub.map_sup2]

theorem stack_power_eq_matrix_block (U : J → M.Sub Unit) : (Sub.stack U).rowProductSubmodule ι = matrixBlock fun j => (U j).pow ι := by
  ext x
  simp only [Sub.mem_product_iff, Sub.mem_pi2, mem_matrix_block_iff, Sub.mem_step_iff_fixed]
  exact forall_comm

theorem matrix_block_comap (t : Matrix κ ι R) (Y : J → M.Sub κ) : matrixBlock (fun j => (Y j).comap2 t) =
    (matrixBlock Y).comap2 (kroneckerIdentity (Unit × J) t) := by
  ext x
  simp only [mem_matrix_block_iff, Sub.mem_comap2, kronecker_identity_action_apply]

theorem matrix_block_map (t : Matrix κ ι R) (Y : J → M.Sub ι) : matrixBlock (fun j => (Y j).map t) =
    (matrixBlock Y).map (kroneckerIdentity (Unit × J) t) := by
  ext y
  simp only [mem_matrix_block_iff, Sub.mem_map2]
  refine ⟨fun hy => ?_, ?_⟩
  · choose x hx hxy using hy
    exact ⟨fun q => x q.2.2 q.1, hx,
      funext fun ⟨k, _, j⟩ => (kronecker_identity_action_apply t _ k _).trans (congrFun (hxy j) k)⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (kronecker_identity_action_apply t x k ((), j)).symm⟩

theorem app_matrix_block (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (matrixBlock Y) = matrixBlock fun j => φ.app ι (Y j) := by
  simp only [matrixBlock, φ.comapComm, Hom.app_pi]

def dropUnit (X : M.Sub (ι × Unit)) : M.Sub ι := X.comap2 (selectionMatrix R Prod.fst)

theorem mem_drop_unit_iff {X : M.Sub (ι × Unit)} {x} :
    x ∈ (dropUnit X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := Sub.mem_comap_reindex

private theorem dropUnit_eq_map (X : M.Sub (ι × Unit)) :
    dropUnit X = X.map (selectionMatrix R fun i : ι => (i, ())) := by
  classical
  exact (Sub.map_eq_comap_of_inverse ((selection_mul_selection _ _).trans selection_id) ((selection_mul_selection _ _).trans selection_id) _).symm

theorem drop_unit_mono {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : dropUnit X ≤ dropUnit Y := Sub.comap_mono2 _ h

theorem drop_unit_inf (X Y : M.Sub (ι × Unit)) : dropUnit (X ⊓ Y) = dropUnit X ⊓ dropUnit Y := Sub.comap_inf2 _ _ _

theorem drop_unit_sup (X Y : M.Sub (ι × Unit)) : dropUnit (X ⊔ Y) = dropUnit X ⊔ dropUnit Y := by
  simp only [dropUnit_eq_map, Sub.map_sup2]

theorem drop_unit_power_eq_pow (U : M.Sub Unit) : dropUnit (U.rowProductSubmodule ι) = U.pow ι := by
  ext x
  simp only [mem_drop_unit_iff, Sub.mem_product_iff, Sub.mem_step_iff_fixed]

theorem drop_unit_comap_insert_unit (S : M.Sub ι) : dropUnit (S.comap2 (selectionMatrix R fun i => (i, ()))) = S := by
  ext
  exact mem_drop_unit_iff.trans Sub.mem_comap_reindex

private theorem kronecker_action_const_unit {W : Type u} [AddCommGroup W] [Module R W] (t : Matrix κ ι R)
    (x : ι → W) : act2 W (kroneckerIdentity Unit t) (fun p : ι × Unit => x p.1) = fun p => act2 W t x p.1 :=
  funext fun p => kronecker_identity_action_apply t _ p.1 p.2

theorem drop_unit_comap (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    dropUnit (X.comap2 (kroneckerIdentity Unit t)) = (dropUnit X).comap2 t := by
  ext x
  simp only [mem_drop_unit_iff, Sub.mem_comap2, kronecker_action_const_unit]

theorem drop_unit_map (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    dropUnit (X.map (kroneckerIdentity Unit t)) = (dropUnit X).map t := by
  ext y
  simp only [mem_drop_unit_iff, Sub.mem_map2]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, ?_⟩
  · exact ⟨fun i => x (i, ()), hx,
      funext fun k => (kronecker_identity_action_apply t x k ()).symm.trans (congrFun hxy (k, ()))⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, kronecker_action_const_unit t z⟩
end SignedDigitExpansion

section DimensionTheory2
open FiniteRankModel
variable {M : FiniteRankModel.{u} R}

theorem measure_matrix_block (Y : J → M.Sub ι) : size2 (M := M) (matrixBlock Y) = ∑ j, size2 (Y j) :=
  (dim_comap_selection_matrix (M := M) ((Equiv.refl ι).prodCongr (Equiv.punitProd J)).symm _).trans (dim_prod Y)

theorem exists_limit_of_antitone (X : M.Sub (ι × Unit)) : size2 (M := M) (dropUnit X) = size2 X :=
  dim_comap_selection_matrix (M := M) (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem lower_power_le_lift (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) : B.rowProductSubmodule ι ≤ StrictMeasuredSystem.lift S :=
  StrictMeasuredSystem.lift_bot2.ge.trans (StrictMeasuredSystem.lift_le_lift_iff.2 bot_le)

theorem lift_le_upper_power (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) : StrictMeasuredSystem.lift S ≤ A.rowProductSubmodule ι :=
  (StrictMeasuredSystem.lift_le_lift_iff.2 le_top).trans StrictMeasuredSystem.lift_top3.le

theorem lift_map2 (t : Matrix J ι R) (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) :
    StrictMeasuredSystem.lift (S.map t : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub J) =
      (StrictMeasuredSystem.lift S).map (kroneckerIdentity κ t) ⊔ B.rowProductSubmodule J :=
  StrictMeasuredSystem.lift_map2 t S

theorem lift_comap (t : Matrix J ι R) (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub J) :
    StrictMeasuredSystem.lift (S.comap2 t : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) =
      (StrictMeasuredSystem.lift S).comap2 (kroneckerIdentity κ t) ⊓ A.rowProductSubmodule ι :=
  StrictMeasuredSystem.lift_comap t S

theorem measure_eq_lift_sub_lower (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) :
    size2 S = size2 (M := M) (StrictMeasuredSystem.lift S) - size2 (M := M) (B.rowProductSubmodule ι) := by
  rw [StrictMeasuredSystem.dimension_eq_rel_lift_bot, rel_toReal_eq_dim_sub (lower_power_le_lift S)]
end DimensionTheory2
end QuotientLift

end AuxiliaryTheory
