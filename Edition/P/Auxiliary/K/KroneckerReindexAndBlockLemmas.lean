/- Reading edition
Develops reindexing by equivalences, lifting to product index types, Kronecker identity
matrices and block-stacked subobjects, showing relative measures are preserved under
reindexing and add over blocks.
-/

module

public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces
public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.SubobjectBounds
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι ι' κ J : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev kroneckerIdentity (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem kronecker_identity_action_apply (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    act2 M.W (kroneckerIdentity κ t) x = fun p => act2 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

theorem map_stack_kroneckerIdentity (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.stack Y).map (kroneckerIdentity J t) = Sub.stack fun j => (Y j).map t := by
  ext x
  simp only [mem_map2, mem_pi2, kronecker_identity_action_apply]
  refine ⟨fun ⟨y, hy, e⟩ j => ⟨_, hy j, e ▸ rfl⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun p => y p.2 p.1, hy, funext fun p => congrFun (hyx p.2) p.1⟩

theorem comap_stack_kroneckerIdentity (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.stack Y).comap2 (kroneckerIdentity J t) = Sub.stack fun j => (Y j).comap2 t := by
  ext x
  simp only [mem_comap2, mem_pi2, kronecker_identity_action_apply]

theorem replicate_mono {A B : M.Sub κ} (h : B ≤ A) : B.rowProductSubmodule ι ≤ A.rowProductSubmodule ι :=
  Sub.comap_mono2 _ (Sub.pi_mono2 fun _ => h)

theorem pow_sum_eq_block_sum (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).blockSum (U.pow κ) := by
  ext x
  simp only [mem_step_iff_fixed, mem_prod2, Sum.forall]

omit [Fintype ι] in
theorem selection_mul_selection_symm [DecidableEq ι] (e : ι ≃ κ) : selectionMatrix R e * selectionMatrix R e.symm = 1 := by
  rw [selection_mul_selection, Equiv.symm_comp_self, selection_id]

theorem comap_selection_eq_map_symm (e : ι ≃ κ) (A : M.Sub ι) : A.comap2 (selectionMatrix R e) = A.map (selectionMatrix R e.symm) := by
  classical
  exact (Sub.map_eq_comap_of_inverse (by simpa using selection_mul_selection_symm (R := R) e.symm) (selection_mul_selection_symm e) A).symm

theorem comap_selection_comap_symm (e : ι ≃ κ) (A : M.Sub ι) :
    (A.comap2 (selectionMatrix R e)).comap2 (selectionMatrix R e.symm) = A := by
  classical
  simp [Sub.comap_comap2, selection_mul_selection_symm]

theorem comap_selection_le_iff (e : ι ≃ κ) {A B : M.Sub ι} : A.comap2 (selectionMatrix R e) ≤ B.comap2 (selectionMatrix R e) ↔ A ≤ B :=
  ⟨fun h => by simpa [comap_selection_comap_symm] using Sub.comap_mono2 (selectionMatrix R e.symm) h, Sub.comap_mono2 _⟩

def reindex2 (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.comap2 (selectionMatrix R e)
  invFun B := B.comap2 (selectionMatrix R e.symm)
  left_inv := fun A => comap_selection_comap_symm e A
  right_inv := fun B => by simpa using comap_selection_comap_symm e.symm B
  map_rel_iff' := comap_selection_le_iff e

theorem mem_reindex2 {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (reindex2 e A).1 ↔ (fun i => x (e i)) ∈ A.1 :=
  Sub.mem_comap_reindex
theorem mem_reindex_symm {e : ι ≃ κ} {A : M.Sub κ} {x} :
    x ∈ ((reindex2 e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  Sub.mem_comap_reindex

theorem rel_reindex (N : MeasuredSystem.{u} R) (e : ι ≃ κ) (A B : N.toSubmoduleModel.Sub ι) :
    N.rel (reindex2 e A) (reindex2 e B) = N.rel A B := by
  classical
  simpa [reindex2, comap_selection_eq_map_symm] using N.rel_map_eq (selection_mul_selection_symm e) A B

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := reindex2 (Equiv.prodPUnit ι).symm
theorem mem_up_iff {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := mem_reindex2
theorem up_eq_stack (A : M.Sub ι) : up ι A = Sub.stack fun _ : Unit => A := by
  ext x
  rw [mem_up_iff, mem_pi2]
  exact ⟨fun h _ => h, fun h => h ()⟩
theorem up_pow_eq_replicate (U : M.Sub Unit) : up ι (U.pow ι) = U.rowProductSubmodule ι := by
  ext x
  rw [mem_up_iff, mem_step_iff_fixed, Sub.mem_product_iff]
theorem up_map (t : Matrix ι' ι R) (A : M.Sub ι) :
    up ι' (A.map t) = (up ι A).map (kroneckerIdentity Unit t) := by
  rw [up_eq_stack, up_eq_stack, map_stack_kroneckerIdentity]
theorem up_comap (t : Matrix ι' ι R) (A : M.Sub ι') :
    up ι (A.comap2 t) = (up ι' A).comap2 (kroneckerIdentity Unit t) := by
  rw [up_eq_stack, up_eq_stack, comap_stack_kroneckerIdentity]
theorem rel_up (N : MeasuredSystem.{u} R) (A B : N.toSubmoduleModel.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B :=
  rel_reindex N _ A B

def matrixBlock (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  reindex2 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.stack Y)
theorem mem_matrix_block_iff {Y : J → M.Sub ι} {x} : x ∈ (matrixBlock Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  mem_reindex2.trans mem_pi2
theorem matrix_block_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : matrixBlock Y ≤ matrixBlock Z :=
  (reindex2 _).monotone (Sub.pi_mono2 h)
theorem matrixBlock_pow_eq_replicate_stack (U : J → M.Sub Unit) : (matrixBlock fun j => (U j).pow ι) = (Sub.stack U).rowProductSubmodule ι := by
  ext x
  simp only [mem_matrix_block_iff, Sub.mem_product_iff, mem_step_iff_fixed, mem_pi2]
  exact forall_comm
theorem rel_matrixBlock (N : MeasuredSystem.{u} R) (Y Z : J → N.toSubmoduleModel.Sub ι) :
    N.rel (matrixBlock Y) (matrixBlock Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [matrixBlock, matrixBlock, rel_reindex, MeasuredSystem.rel_stack]
theorem map_matrixBlock_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (matrixBlock Y).map (kroneckerIdentity (Unit × J) t) ≤ matrixBlock fun j => (Y j).map t := by
  refine Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map2.1 hy
  exact mem_matrix_block_iff.2 fun j => mem_map2.2 ⟨_, mem_matrix_block_iff.1 hx j, by rw [kronecker_identity_action_apply]⟩

private theorem map_pow_le_pow (t : Matrix ι' ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow ι' := by
  refine Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map2.1 hy
  refine mem_step_iff_fixed.2 fun k => ?_
  have e : (fun _ : Unit => act2 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [arithmeticAction_apply, Finset.sum_apply]
  exact e ▸ U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_step_iff_fixed.1 hx i)

theorem map_gradedPiece_le (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.map_sup2]
  exact sup_le_sup
    (le_inf (map_mono2 _ inf_le_left) ((map_mono2 _ inf_le_right).trans (map_pow_le_pow t a)))
    (map_pow_le_pow t b)

theorem gradedPiece_sum (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.blockSum T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).blockSum (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [pow_sum_eq_block_sum, pow_sum_eq_block_sum, prod_inf_prod, ← prod_sup]

theorem rel_gradedPiece_eq_sub_dim {N : FiniteRankModel.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = FiniteRankModel.size2 (S ⊓ a) - FiniteRankModel.size2 (S ⊓ b) := by
  have e : S ⊓ a ⊓ b = S ⊓ a ⊓ (S ⊓ b) := by rw [inf_inf_inf_comm, inf_idem, inf_assoc]
  rw [MeasuredSystem.rel_sup_left, MeasuredSystem.rel_eq_of_inf_eq _ e, FiniteRankModel.rel_toReal_eq_dim_sub (inf_le_inf_left _ h)]

section SubmoduleSequence
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem quotient_embed_le_upper (S : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι) : quotientEmbed S ≤ A.rowProductSubmodule ι :=
  (quotientEmbed_le_iff.2 le_top).trans_eq quotientEmbed_top
theorem lower_le_quotient_embed (S : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι) : B.rowProductSubmodule ι ≤ quotientEmbed S :=
  quotientEmbed_bot.symm.trans_le (quotientEmbed_le_iff.2 bot_le)
theorem quotient_embed_of_interval {X : M.Sub (ι × κ)} (h₁ : B.rowProductSubmodule ι ≤ X) (h₂ : X ≤ A.rowProductSubmodule ι) :
    quotientEmbed (quotientOf hBA X) = X := by
  rw [quotientEmbed_quotientOf, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem mem_quotientEmbed_blockSum {S : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι} {T : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι'} {x} :
    x ∈ (quotientEmbed (S.blockSum T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (quotientEmbed S).1 ∧
        (fun p => x (.inr p.1, p.2)) ∈ (quotientEmbed T).1 := by
  refine ⟨fun ⟨h, hS⟩ => ?_, fun ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ =>
    ⟨Sum.forall.2 ⟨h₁, h₂⟩, Sub.mem_prod2.2 ⟨h₁', h₂'⟩⟩⟩
  have hS' := Sub.mem_prod2.1 hS
  exact ⟨⟨fun i => h (.inl i), hS'.1⟩, ⟨fun i => h (.inr i), hS'.2⟩⟩
end SubmoduleSequence

theorem quotientEmbed_quotientOf_up {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    quotientEmbed (quotientOf h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [quotientEmbed_quotientOf, OrderIso.map_sup, OrderIso.map_inf, up_pow_eq_replicate, up_pow_eq_replicate]

end AuxiliaryTheory.SubobjectBounds
