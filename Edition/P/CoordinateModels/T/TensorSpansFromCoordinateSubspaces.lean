/- Reading edition
Builds a section pair (t, s) for any subspace b of ι → K (finite ι), identifying
((U.pow (Fin r)).map t).1 with tensorSpan b U of size r * relativeDimension U. Shows
x ∈ tensorSpan b U iff x ∈ (U.pow ι).1 and every dual functional sends x into b.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.QuotientDescent
open FiniteRankModel SubmoduleModel Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IsSectionPair (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  columns_mem : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem exists_section_pair (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IsSectionPair b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hvMem => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hvMem⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section MatrixAction
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem matrix_action_smul_const (t : Matrix κ ι K) (v : ι → K) (w : W) : matrixAction W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [matrixAction_apply, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem matrix_action_eq_sum (t : Matrix κ ι K) (y : ι → W) : matrixAction W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [matrixAction_apply]

theorem dual_matrix_action (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (matrixAction W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [matrixAction_apply, mulVec, dotProduct]
end MatrixAction

variable {M : FiniteRankModel.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev tensorSpan (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSubmoduleModel.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSubmoduleModel.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem smul_const_mem_pow {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toSubmoduleModel.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.mem_pow.2 fun i => U.1.smul_mem (v i) hw

theorem IsSectionPair.map_pow_eq_tensor_span (h : IsSectionPair b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = tensorSpan b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [matrix_action_eq_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.columns_mem j, y j, Sub.mem_pow.1 hy j, rfl⟩
  · rintro _ ⟨v, hvMem, w, hw, rfl⟩
    exact ⟨_, smul_const_mem_pow (s *ᵥ v) hw, by rw [matrix_action_smul_const, h.fix v hvMem]⟩

theorem IsSectionPair.dim_map_pow_eq (h : IsSectionPair b t s) (U : M.Sub Unit) : relativeDimension ((U.pow (Fin r)).map t : M.Sub ι) = r * relativeDimension U := by
  have ker : (Sub.comap2 t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : matrixAction M.toSubmoduleModel.W t y = 0 := hy
    have := congrArg (matrixAction M.toSubmoduleModel.W s) e
    rwa [matrixAction_comp_apply, h.left_inv, matrixAction_one_apply, map_zero] at this
  have := dim_eq_map_add_ker t (U.pow (Fin r))
  rw [ker, inf_bot_eq, dim_bot, add_zero, dim_pow, Fintype.card_fin] at this
  exact this.symm

theorem mem_tensor_span_iff {U : M.Sub Unit} {x : ι → M.toSubmoduleModel.W} :
    x ∈ tensorSpan b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSubmoduleModel.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := exists_section_pair b
  rw [← h.map_pow_eq_tensor_span]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.map_pow_le t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [dual_matrix_action, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.columns_mem j)
  · rintro ⟨hx, hl⟩
    refine ⟨matrixAction _ s x, Sub.map_pow_le s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := dual_matrix_action l t (matrixAction _ s x)
    rw [dual_matrix_action l s, h.fix _ (hl l)] at e
    exact congrFun e i

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.QuotientDescent
