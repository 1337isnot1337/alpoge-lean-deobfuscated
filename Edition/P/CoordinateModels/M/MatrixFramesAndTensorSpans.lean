/- Reading edition
Defines matrix frames with left inverses for coordinate subspaces, proves every subspace
admits a frame of its dimension, and characterizes tensor-product spans via dual
functionals and dimension scaling.
-/

module

public import P.Analytic.L.LibraryRootAggregator
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.RankData
open FiniteRankModel SubmoduleModel Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IsFrame2 (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K)
    (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  colMem : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem exists_section_pair (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K)
      (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame2 b t s := by
  classical
  let T := b.subtype ∘ₗ (Module.finBasis K b).equivFun.symm.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.injective_subtype.comp (LinearEquiv.injective _)))
  refine ⟨T.toMatrix', S.toMatrix', ⟨?_, fun j => ?_, fun v hWitness => ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · simp only [LinearMap.toMatrix'_apply]
    exact ((Module.finBasis K b).equivFun.symm _).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v :=
      ⟨(Module.finBasis K b).equivFun ⟨v, hWitness⟩, by simp [T]⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS]
    rfl

section GroupAction2
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem matrix_action_smul_const (t : Matrix κ ι K) (v : ι → K) (w : W) :
    act2 W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k; simp [arithmeticAction_apply, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem dual_matrix_action (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (act2 W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k; simp [arithmeticAction_apply, mulVec, dotProduct]
end GroupAction2

variable {M : FiniteRankModel.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K}
  {s : Matrix (Fin r) ι K}

abbrev tensorSpan (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSubmoduleModel.W) :=
  Submodule.span K
    {x | ∃ v ∈ b, ∃ w : M.toSubmoduleModel.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem IsFrame2.map_pow_eq_tensor_span (h : IsFrame2 b t s) (U : M.Sub Unit) :
    ((U.pow (Fin r)).map t).1 = tensorSpan b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [show act2 _ t y = ∑ j, fun i => t i j • y j by funext; simp [arithmeticAction_apply]]
    exact sum_mem fun j _ =>
      Submodule.subset_span ⟨_, h.colMem j, y j, Sub.mem_step_iff_fixed.1 hy j, rfl⟩
  · rintro _ ⟨v, hWitness, w, hw, rfl⟩
    exact ⟨fun j => (s *ᵥ v) j • w, Sub.mem_step_iff_fixed.2 fun j => U.1.smul_mem _ hw,
      by rw [matrix_action_smul_const, h.fix v hWitness]⟩

theorem IsFrame2.dim_map_pow_eq (h : IsFrame2 b t s) (U : M.Sub Unit) :
    size2 ((U.pow (Fin r)).map t : M.Sub ι) = r * size2 U := by
  have hk : SubmoduleModel.Sub.comap2 t (⊥ : M.Sub ι) = ⊥ := bot_unique fun x hx => by
    rw [Sub.val_bot2, Submodule.mem_bot, ← arithmeticAction_one_apply (R := K) x, ← h.left_inv, arithmeticAction_mul_apply,
      (Submodule.mem_bot K).1 hx, map_zero]
  have e := dim_eq_map_add_ker t (U.pow (Fin r))
  rw [hk, inf_bot_eq, dim_bot, add_zero, dim_pow, Fintype.card_fin] at e
  exact e.symm

theorem mem_tensor_span_iff {U : M.Sub Unit} {x : ι → M.toSubmoduleModel.W} :
    x ∈ tensorSpan b U ↔
      x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSubmoduleModel.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := exists_section_pair b
  rw [← h.map_pow_eq_tensor_span U]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.map_pow_le t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    rw [dual_matrix_action, show t *ᵥ _ = ∑ j, (l (y j)) • fun i => t i j by
      funext; simp [mulVec, dotProduct, mul_comm]]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.colMem j)
  · rintro ⟨hx, hl⟩
    refine ⟨act2 _ s x, Sub.map_pow_le s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := congrFun (dual_matrix_action l t (act2 _ s x)) i
    simp only [Module.Dual.eval_apply] at e ⊢
    rw [e, dual_matrix_action, h.fix _ (hl l)]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.RankData
