/- Reading edition
Shows dimension is invariant under selection comaps along bijections and under maps with
trivial kernel, and characterizes membership in finite infima of subobjects.
-/

module

public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dim_comap_selection_matrix (e : κ ≃ ι) (X : M.Sub κ) : size2 (M := M) (X.comap2 (selectionMatrix R e)) = size2 X := by
  have hbot : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (selectionMatrix R e) (⊥ : M.Sub κ) = ⊥ := by
    ext x
    simp only [mem_comap_reindex, val_bot2, Submodule.mem_bot]
    refine ⟨fun hx => funext fun i => ?_, fun hx => by subst hx; rfl⟩
    simpa using congrFun hx (e.symm i)
  have htop : SubmoduleModel.Sub.map (M := M.toSubmoduleModel) (selectionMatrix R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp only [mem_map_reindex, val_top, Submodule.mem_top, true_and, iff_true]
    exact ⟨y ∘ e.symm, by ext; simp⟩
  rw [dim_eq_map_add_ker (selectionMatrix R e), map_comap_eq2, htop, top_inf_eq, hbot, inf_bot_eq, dim_bot, add_zero]

omit [Fintype κ] in
theorem mem_iInf_of_finite [Finite κ] {S : κ → M.Sub ι} {y} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact mem_finset_inf.trans (by simp)

theorem dim_map_of_comap_bot {t : Matrix κ ι R} (h : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) t ⊥ = ⊥)
    (A : M.Sub ι) : size2 (M := M) (A.map t) = size2 A := by
  rw [dim_eq_map_add_ker t A, h, inf_bot_eq, dim_bot, add_zero]

end FiniteRankModel
end AuxiliaryTheory
