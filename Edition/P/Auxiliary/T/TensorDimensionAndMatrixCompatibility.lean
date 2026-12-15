/- Reading edition
Characterizes tensor membership through rows and columns and uses dimension
multiplicativity to prove compatibility with matrix images and finite joins.
-/

module
public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
import P.Auxiliary.D.DimensionUnderSelectionComap
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace FiltrationTheory2
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem mem_vectorTimesRow_iff {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  rw [SubmoduleModel.Sub.vectorTimesRow, val_inf, Submodule.mem_inf, mem_pi2]
  refine and_congr Iff.rfl (mem_comap2.trans (mem_pi2.trans (forall_congr' fun i => ?_)))
  refine iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  show ∑ q : ι × κ, _ • x q = x (i, k)
  rw [Finset.sum_eq_single (i, k) (fun q _ hq => by aesop (add simp Prod.ext_iff)) (by simp)]
  simp

theorem tensor_mono {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.vectorTimesRow T ≤ S'.vectorTimesRow T' :=
  fun _ hx => mem_vectorTimesRow_iff.2 ⟨fun k => h ((mem_vectorTimesRow_iff.1 hx).1 k), fun i => h' ((mem_vectorTimesRow_iff.1 hx).2 i)⟩

theorem inf_tensor (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').vectorTimesRow T = S.vectorTimesRow T ⊓ S'.vectorTimesRow T := by
  ext x
  simp [mem_vectorTimesRow_iff, forall_and]
  tauto

theorem bot_tensor (T : M.Sub κ) : (⊥ : M.Sub ι).vectorTimesRow T = ⊥ :=
  bot_unique fun _ hx => (Submodule.mem_bot K).2 <| funext fun p =>
    congrFun ((Submodule.mem_bot K).1 ((mem_vectorTimesRow_iff.1 hx).1 p.2)) p.1

theorem tensor_swap_eq_comap2 (S : M.Sub ι) (T : M.Sub κ) : T.vectorTimesRow S = (S.vectorTimesRow T).comap2 (selectionMatrix K (Equiv.prodComm ι κ)) := by
  ext x
  rw [mem_comap_reindex, mem_vectorTimesRow_iff, mem_vectorTimesRow_iff]
  exact And.comm

theorem tensor_le_comap_swap_iff {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.vectorTimesRow S ≤ B.comap2 (selectionMatrix K (Equiv.prodComm ι κ)) ↔ S.vectorTimesRow T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (tensor_swap_eq_comap2 S T).trans_le (comap_mono2 _ h)⟩
  have := mem_comap_reindex.1 (h (show x ∘ Prod.swap ∈ (T.vectorTimesRow S).1 from mem_vectorTimesRow_iff.2 (mem_vectorTimesRow_iff.1 hx).symm))
  exact this

omit [Fintype ι'] [Fintype κ'] in
theorem kronecker_action_column (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => act2 M.W (t ⊗ₖ t') x (i', k')) = act2 M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem kronecker_action_row (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => act2 M.W (t ⊗ₖ t') x (i', k')) = act2 M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, smul_comm (t _ _)]
  exact Finset.sum_comm

theorem map_kronecker_le_tensor (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.vectorTimesRow T).map (t ⊗ₖ t') ≤ (S.map t).vectorTimesRow (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hc, hr⟩ := mem_vectorTimesRow_iff.1 hx
  refine mem_vectorTimesRow_iff.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · rw [kronecker_action_column]
    exact mem_map2.2 ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hc k), rfl⟩
  · rw [kronecker_action_row]
    exact mem_map2.2 ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hr i), rfl⟩

theorem tensor_comap_le_comap_kronecker (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.comap2 t).vectorTimesRow (T.comap2 t') ≤ (S.vectorTimesRow T).comap2 (t ⊗ₖ t') :=
  map_le_iff_le_comap2.1 <| (map_kronecker_le_tensor _ _ t t').trans <|
    tensor_mono ((gc_map_comap2 t).l_u_le S) ((gc_map_comap2 t').l_u_le T)

theorem tensor_inf_ker_kronecker_one [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.vectorTimesRow T ⊓ comap2 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ comap2 t ⊥).vectorTimesRow T := by
  ext x
  have hcol : ∀ k, act2 M.W t (fun i => x (i, k)) = fun i' => act2 M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k) :=
    fun k => by simp [kronecker_action_column, Matrix.one_apply]
  simp only [val_inf, Submodule.mem_inf, mem_vectorTimesRow_iff, mem_comap2, val_bot2, Submodule.mem_bot, hcol,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

private theorem tensor_inf_ker_one_kronecker [DecidableEq ι] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix κ' κ K) :
    S.vectorTimesRow T ⊓ comap2 ((1 : Matrix ι ι K) ⊗ₖ t) ⊥ = S.vectorTimesRow (T ⊓ comap2 t ⊥) := by
  ext x
  have hActionKronecker : ∀ i, act2 M.W t (fun k => x (i, k)) = fun k' => act2 M.W ((1 : Matrix ι ι K) ⊗ₖ t) x (i, k') :=
    fun i => by simp [kronecker_action_row, Matrix.one_apply]
  simp only [val_inf, Submodule.mem_inf, mem_vectorTimesRow_iff, mem_comap2, val_bot2, Submodule.mem_bot, hActionKronecker,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

def TensorDimMultiplicative2 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubmoduleModel.Generated 𝒰 ι S → SubmoduleModel.Generated 𝒰' κ T →
    size2 (M := M) (S.vectorTimesRow T) = size2 S * size2 T

namespace TensorDimMultiplicative2
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : TensorDimMultiplicative2 𝒰 𝒰')
include h

theorem symm : TensorDimMultiplicative2 𝒰' 𝒰 := fun _ _ _ _ S T hS hT => by
  rw [tensor_swap_eq_comap2 T S, dim_comap_selection_matrix, h T S hT hS, mul_comm]

theorem map_kronecker_one [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated 𝒰 ι S) (hT : SubmoduleModel.Generated 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.vectorTimesRow T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).vectorTimesRow T := by
  refine eq_of_le_of_dim_le ((map_kronecker_le_tensor S T t 1).trans_eq (by simp)) ?_
  have e₁ := dim_eq_map_add_ker (t ⊗ₖ (1 : Matrix κ κ K)) (S.vectorTimesRow T)
  rw [tensor_inf_ker_kronecker_one, h S T hS hT, h _ T (hS.inf ((SubmoduleModel.Generated.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - size2 T * dim_eq_map_add_ker t S

theorem map_one_kronecker [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated 𝒰 ι S) (hT : SubmoduleModel.Generated 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.vectorTimesRow T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.vectorTimesRow (T.map t) := by
  refine eq_of_le_of_dim_le ((map_kronecker_le_tensor S T 1 t).trans_eq (by simp)) ?_
  have e₁ := dim_eq_map_add_ker ((1 : Matrix ι ι K) ⊗ₖ t) (S.vectorTimesRow T)
  rw [tensor_inf_ker_one_kronecker, h S T hS hT, h S _ hS (hT.inf ((SubmoduleModel.Generated.bot κ').comap t))] at e₁
  rw [h S _ hS (hT.map t)]
  linear_combination e₁ - size2 S * dim_eq_map_add_ker t T

theorem map_kronecker {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated 𝒰 ι S) (hT : SubmoduleModel.Generated 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.vectorTimesRow T).map (t ⊗ₖ t') = (S.map t).vectorTimesRow (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← map_map2,
    h.map_one_kronecker hS hT, h.map_kronecker_one hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

theorem sup_tensor {S S' : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated 𝒰 ι S) (hS' : SubmoduleModel.Generated 𝒰 ι S')
    (hT : SubmoduleModel.Generated 𝒰' κ T) : (S ⊔ S').vectorTimesRow T = S.vectorTimesRow T ⊔ S'.vectorTimesRow T := by
  refine (eq_of_le_of_dim_le (sup_le (tensor_mono le_sup_left le_rfl) (tensor_mono le_sup_right le_rfl)) ?_).symm
  have e₁ := dim_sup_add_dim_inf (S.vectorTimesRow T) (S'.vectorTimesRow T)
  rw [← inf_tensor, h S T hS hT, h S' T hS' hT, h _ T (hS.inf hS') hT] at e₁
  rw [h _ T (hS.sup hS') hT]
  linear_combination size2 T * dim_sup_add_dim_inf S S' - e₁

theorem iSup_tensor_le {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, SubmoduleModel.Generated 𝒰 ι (S j))
    (hT : SubmoduleModel.Generated 𝒰' κ T) : SubmoduleModel.Sub.vectorTimesRow (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).vectorTimesRow T : M.Sub (ι × κ)) := by
  classical
  suffices ∀ s : Finset J, (s.sup S).vectorTimesRow T ≤ s.sup fun j => (S j).vectorTimesRow T by
    simpa only [Finset.sup_univ_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bot_tensor]
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.sup_tensor (hS j) (.finset_sup2 s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem iSup_tensor_iSup_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, SubmoduleModel.Generated 𝒰 ι (S j)) (hT : ∀ j, SubmoduleModel.Generated 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).vectorTimesRow (T j') ≤ B) : SubmoduleModel.Sub.vectorTimesRow (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : SubmoduleModel.Generated 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .finset_sup2 _ fun j _ => hT j
  refine (h.iSup_tensor_le hS hT').trans (iSup_le fun j => tensor_le_comap_swap_iff.1 ?_)
  exact (h.symm.iSup_tensor_le hT (hS j)).trans (iSup_le fun j' => tensor_le_comap_swap_iff.2 (hB j j'))
end TensorDimMultiplicative2

end FiltrationTheory2
end LocalModels
end AuxiliaryTheory
