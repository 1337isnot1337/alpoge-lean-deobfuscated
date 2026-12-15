/- Reading edition
Develops matrix blocks and removal of a unit coordinate, proves compatibility with lattice
and matrix operations, and computes the measure of a subquotient from its lift.
-/

module

public import P.Auxiliary.S.SubquotientsAndAssociatedGradedMaps
public import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities
public import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace BlockSubquotient
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def kroneckerIdentity (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem kronecker_identity_action_apply {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : act2 W (kroneckerIdentity μ t) x (k, m) = act2 W t (fun i => x (i, m)) k := by
  classical
  simp [kroneckerIdentity, arithmeticAction_apply, Fintype.sum_prod_type, Matrix.one_apply]

section SignedDigitExpansion
variable {M N : SubmoduleModel.{u} R}
def matrixBlock (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.stack Y).comap2 (selectionMatrix R fun p : ι × J => (p.1, (), p.2))

theorem mem_matrix_block_iff {Y : J → M.Sub ι} {x} : x ∈ (matrixBlock Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  mem_comap_reindex.trans mem_pi2

theorem matrix_block_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : matrixBlock Y ≤ matrixBlock Z := comap_mono2 _ (pi_mono2 h)

theorem matrix_block_inf (Y Z : J → M.Sub ι) : matrixBlock (fun j => Y j ⊓ Z j) = matrixBlock Y ⊓ matrixBlock Z := by
  rw [matrixBlock, pi_inf, Sub.comap_inf2, matrixBlock, matrixBlock]

theorem matrix_block_sup (Y Z : J → M.Sub ι) : matrixBlock (fun j => Y j ⊔ Z j) = matrixBlock Y ⊔ matrixBlock Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (matrix_block_mono fun _ => le_sup_left) (matrix_block_mono fun _ => le_sup_right))
  choose a ha b hb e using fun j => mem_sup2.1 (mem_matrix_block_iff.1 hx j)
  exact mem_sup2.2 ⟨fun p => a p.2.2 p.1, mem_matrix_block_iff.2 ha, fun p => b p.2.2 p.1, mem_matrix_block_iff.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem stack_power_eq_matrix_block (U : J → M.Sub Unit) : (Sub.stack U).importedIteratedJumpAckermannBound ι = matrixBlock fun j => (U j).pow ι :=
  ext2 fun x => by
    simp only [mem_product_iff, mem_matrix_block_iff, mem_step_iff_fixed]
    exact (forall_congr' fun _ => Sub.mem_pi2).trans forall_comm

theorem matrix_block_comap (t : Matrix κ ι R) (Y : J → M.Sub κ) : matrixBlock (fun j => (Y j).comap2 t) =
    (matrixBlock Y).comap2 (kroneckerIdentity (Unit × J) t) :=
  ext2 fun x => by simp only [mem_matrix_block_iff, Sub.mem_comap2, kronecker_identity_action_apply]

theorem matrix_block_map (t : Matrix κ ι R) (Y : J → M.Sub ι) : matrixBlock (fun j => (Y j).map t) =
    (matrixBlock Y).map (kroneckerIdentity (Unit × J) t) := by
  refine ext2 fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.mem_map2.1 (mem_matrix_block_iff.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, mem_matrix_block_iff.2 hx, funext fun p => ?_⟩
    exact (kronecker_identity_action_apply t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact mem_matrix_block_iff.2 fun j => ⟨_, mem_matrix_block_iff.1 hx j, funext fun k => (kronecker_identity_action_apply t x k ((), j)).symm⟩

theorem app_matrix_block (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (matrixBlock Y) = matrixBlock fun j => φ.app ι (Y j) := by
  rw [matrixBlock, φ.comapComm, φ.app_pi, matrixBlock]

def dropUnit (X : M.Sub (ι × Unit)) : M.Sub ι := X.comap2 (selectionMatrix R Prod.fst)

theorem mem_drop_unit_iff {X : M.Sub (ι × Unit)} {x} : x ∈ (dropUnit X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := mem_comap_reindex

theorem drop_unit_mono {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : dropUnit X ≤ dropUnit Y := comap_mono2 _ h

theorem drop_unit_inf (X Y : M.Sub (ι × Unit)) : dropUnit (X ⊓ Y) = dropUnit X ⊓ dropUnit Y := Sub.comap_inf2 _ X Y

theorem drop_unit_sup (X Y : M.Sub (ι × Unit)) : dropUnit (X ⊔ Y) = dropUnit X ⊔ dropUnit Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (drop_unit_mono le_sup_left) (drop_unit_mono le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := mem_sup2.1 (mem_drop_unit_iff.1 hx)
  exact mem_sup2.2 ⟨fun i => a (i, ()), mem_drop_unit_iff.2 ha, fun i => b (i, ()), mem_drop_unit_iff.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem drop_unit_power_eq_pow (U : M.Sub Unit) : dropUnit (U.importedIteratedJumpAckermannBound ι) = U.pow ι :=
  ext2 fun x => by simp only [mem_drop_unit_iff, mem_product_iff, mem_step_iff_fixed]

theorem drop_unit_comap_insert_unit (S : M.Sub ι) : dropUnit (S.comap2 (selectionMatrix R fun i => (i, ()))) = S :=
  ext2 fun _ => mem_drop_unit_iff.trans mem_comap_reindex

theorem drop_unit_comap (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    dropUnit (X.comap2 (kroneckerIdentity Unit t)) = (dropUnit X).comap2 t :=
  ext2 fun x => by
    rw [mem_drop_unit_iff, Sub.mem_comap2, Sub.mem_comap2, mem_drop_unit_iff]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => kronecker_identity_action_apply t _ p.1 p.2))

theorem drop_unit_map (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    dropUnit (X.map (kroneckerIdentity Unit t)) = (dropUnit X).map t := by
  refine ext2 fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.mem_map2.1 (mem_drop_unit_iff.1 hy)
    exact ⟨fun i => x (i, ()), mem_drop_unit_iff.2 hx, funext fun k => (kronecker_identity_action_apply t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_drop_unit_iff.2 ⟨_, mem_drop_unit_iff.1 hx, funext fun p => kronecker_identity_action_apply t _ p.1 p.2⟩
end SignedDigitExpansion

section EquivariantBounds
open FiniteRankModel
variable {M : FiniteRankModel.{u} R}

theorem measure_matrix_block (Y : J → M.Sub ι) : size2 (M := M) (matrixBlock Y) = ∑ j, size2 (Y j) :=
  (dim_comap_selection_matrix ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (dim_prod Y)

theorem exists_limit_of_antitone (X : M.Sub (ι × Unit)) : size2 (M := M) (dropUnit X) = size2 X := dim_comap_selection_matrix (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem lower_power_le_lift (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) : B.importedIteratedJumpAckermannBound ι ≤ StrictMeasuredSystem.lift S :=
  StrictMeasuredSystem.lift_bot2.symm.trans_le (StrictMeasuredSystem.lift_le_lift_iff.2 bot_le)

theorem lift_le_upper_power (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) : StrictMeasuredSystem.lift S ≤ A.importedIteratedJumpAckermannBound ι :=
  (StrictMeasuredSystem.lift_le_lift_iff.2 le_top).trans_eq StrictMeasuredSystem.lift_top3

theorem lift_map2 (t : Matrix J ι R) (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) :
    StrictMeasuredSystem.lift (S.map t : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub J) = (StrictMeasuredSystem.lift S).map (kroneckerIdentity κ t) ⊔ B.importedIteratedJumpAckermannBound J := StrictMeasuredSystem.lift_map2 t S

theorem lift_comap (t : Matrix J ι R) (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub J) :
    StrictMeasuredSystem.lift (S.comap2 t : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) = (StrictMeasuredSystem.lift S).comap2 (kroneckerIdentity κ t) ⊓ A.importedIteratedJumpAckermannBound ι :=
  StrictMeasuredSystem.lift_comap t S

theorem measure_eq_lift_sub_lower (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA h).Sub ι) :
    size2 S = size2 (M := M) (StrictMeasuredSystem.lift S) - size2 (M := M) (B.importedIteratedJumpAckermannBound ι) :=
  (StrictMeasuredSystem.dimension_eq_rel_lift_bot S).trans (rel_toReal_eq_dim_sub (lower_power_le_lift S))
end EquivariantBounds
end BlockSubquotient

end AuxiliaryTheory
