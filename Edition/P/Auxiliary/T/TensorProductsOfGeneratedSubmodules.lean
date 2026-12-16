/- Reading edition
Proves meet, swap, and Kronecker-action laws for submodule tensor products. Given
TensorDimMultiplicative2 on generated families, proves Kronecker-map and join laws.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxioms
import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace SupportProducts
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem mem_submoduleProduct_iff {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.submoduleProduct T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_pi2 (mem_comap2.trans (mem_pi2.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (matrixAction_of_selection_entries Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem tensor_mono {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.submoduleProduct T ≤ S'.submoduleProduct T' :=
  fun _ hx => mem_submoduleProduct_iff.2 ⟨fun k => h ((mem_submoduleProduct_iff.1 hx).1 k), fun i => h' ((mem_submoduleProduct_iff.1 hx).2 i)⟩

theorem inf_tensor (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').submoduleProduct T = S.submoduleProduct T ⊓ S'.submoduleProduct T := ext2 fun x => by
  simp only [mem_submoduleProduct_iff, mem_inf2, forall_and]
  tauto

theorem bot_tensor (T : M.Sub κ) : (⊥ : M.Sub ι).submoduleProduct T = ⊥ := bot_unique fun _ hx =>
  mem_bot2.2 (funext fun p => congrFun (mem_bot2.1 ((mem_submoduleProduct_iff.1 hx).1 p.2)) p.1)

theorem tensor_swap_eq_comap2 (S : M.Sub ι) (T : M.Sub κ) : T.submoduleProduct S = (S.submoduleProduct T).comap2 (selectionMatrix K (Equiv.prodComm ι κ)) :=
  ext2 fun x => by
    rw [mem_comap_reindex, mem_submoduleProduct_iff, mem_submoduleProduct_iff]
    exact and_comm

theorem tensor_le_comap_swap_iff {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.submoduleProduct S ≤ B.comap2 (selectionMatrix K (Equiv.prodComm ι κ)) ↔ S.submoduleProduct T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (tensor_swap_eq_comap2 S T).trans_le (comap_mono2 _ h)⟩
  exact mem_comap_reindex (x := fun p => x p.swap).1 (h (mem_submoduleProduct_iff.2 (mem_submoduleProduct_iff.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem kronecker_action_column (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => matrixAction M.W (t ⊗ₖ t') x (i', k')) = matrixAction M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [matrixAction_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem kronecker_action_row (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => matrixAction M.W (t ⊗ₖ t') x (i', k')) = matrixAction M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [matrixAction_apply, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem map_kronecker_le_tensor (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.submoduleProduct T).map (t ⊗ₖ t') ≤ (S.map t).submoduleProduct (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_submoduleProduct_iff.1 hx
  refine mem_submoduleProduct_iff.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (kronecker_action_column t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (kronecker_action_row t t' x i').symm⟩

theorem tensor_comap_le_comap_kronecker (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.comap2 t).submoduleProduct (T.comap2 t') ≤ (S.submoduleProduct T).comap2 (t ⊗ₖ t') :=
  map_le_iff_le_comap2.1 ((map_kronecker_le_tensor _ _ t t').trans (tensor_mono (map_le_iff_le_comap2.2 le_rfl) (map_le_iff_le_comap2.2 le_rfl)))

theorem tensor_inf_ker_kronecker_one [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.submoduleProduct T ⊓ comap2 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ comap2 t ⊥).submoduleProduct T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => matrixAction M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      matrixAction M.W t fun i => x (i, k) := fun x k => by
    simp [kronecker_action_column, Matrix.one_apply]
  refine ext2 fun x => ?_
  simp only [mem_inf2, mem_submoduleProduct_iff, mem_comap2, mem_bot2, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def TensorDimMultiplicative2 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubmoduleModel.Generated 𝒰 ι S → SubmoduleModel.Generated 𝒰' κ T →
    relativeDimension (M := M) (S.submoduleProduct T) = relativeDimension S * relativeDimension T

namespace TensorDimMultiplicative2
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : TensorDimMultiplicative2 𝒰 𝒰')
include h

theorem symm : TensorDimMultiplicative2 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [tensor_swap_eq_comap2, dim_comap_selection_matrix, h S T hS hT, mul_comm]

theorem map_kronecker_one [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated 𝒰 ι S) (hT : SubmoduleModel.Generated 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.submoduleProduct T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).submoduleProduct T := by
  refine eq_of_le_of_dim_le ((map_kronecker_le_tensor S T t 1).trans_eq (by rw [SubmoduleModel.Sub.map_one2])) (le_of_eq ?_)
  have hTensorAux := dim_eq_map_add_ker (t ⊗ₖ (1 : Matrix κ κ K)) (S.submoduleProduct T)
  rw [tensor_inf_ker_kronecker_one, h _ _ hS hT, h _ _ (hS.inf ((SubmoduleModel.Generated.bot _).comap t)) hT, dim_eq_map_add_ker t S] at hTensorAux
  rw [h _ _ (hS.map t) hT]
  linarith

theorem map_one_kronecker [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated 𝒰 ι S) (hT : SubmoduleModel.Generated 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.submoduleProduct T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.submoduleProduct (T.map t) := by
  refine le_antisymm ((map_kronecker_le_tensor S T 1 t).trans_eq (by rw [SubmoduleModel.Sub.map_one2])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.map_kronecker_one hT hS t).ge
    (mem_submoduleProduct_iff (x := fun p => y p.swap).2 (mem_submoduleProduct_iff.1 hy).symm)
  refine ⟨fun p => x p.swap, mem_submoduleProduct_iff.2 (mem_submoduleProduct_iff.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem map_kronecker {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated 𝒰 ι S) (hT : SubmoduleModel.Generated 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.submoduleProduct T).map (t ⊗ₖ t') = (S.map t).submoduleProduct (T.map t') := by
  classical
  rw [← h.map_one_kronecker (hS.map t) hT, ← h.map_kronecker_one hS hT, map_map2, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem sup_tensor {S S' : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated 𝒰 ι S) (hS' : SubmoduleModel.Generated 𝒰 ι S')
    (hT : SubmoduleModel.Generated 𝒰' κ T) : (S ⊔ S').submoduleProduct T = S.submoduleProduct T ⊔ S'.submoduleProduct T := by
  refine (eq_of_le_of_dim_le (sup_le (tensor_mono le_sup_left le_rfl) (tensor_mono le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have hDimSupInf := dim_sup_add_dim_inf (M := M) (S.submoduleProduct T) (S'.submoduleProduct T)
  rw [← inf_tensor, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at hDimSupInf
  rw [h _ _ (hS.sup hS') hT]
  linear_combination relativeDimension T * dim_sup_add_dim_inf S S' - hDimSupInf

theorem iSup_tensor_le {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, SubmoduleModel.Generated 𝒰 ι (S j))
    (hT : SubmoduleModel.Generated 𝒰' κ T) : SubmoduleModel.Sub.submoduleProduct (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).submoduleProduct T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (bot_tensor T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.sup_tensor (hS j) (SubmoduleModel.Generated.finset_sup2 s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem iSup_tensor_iSup_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, SubmoduleModel.Generated 𝒰 ι (S j)) (hT : ∀ j, SubmoduleModel.Generated 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).submoduleProduct (T j') ≤ B) : SubmoduleModel.Sub.submoduleProduct (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : SubmoduleModel.Generated 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ SubmoduleModel.Generated.finset_sup2 _ fun j _ => hT j
  refine (h.iSup_tensor_le hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact tensor_le_comap_swap_iff.1 ((h.symm.iSup_tensor_le hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => tensor_le_comap_swap_iff.2 (hB j j')))
end TensorDimMultiplicative2

end SupportProducts
end LocalModels
end AuxiliaryTheory
