/- Reading edition
Shows block-diagonal matrices act componentwise on stacked subobjects, so stacks commute
with images and preimages, and bounds summed relative values by the relative value of a
power.
-/

module

public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

theorem arithmeticAction_blockDiagonal {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
    {ι κ J : Type} [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W)
    (j : J) :
    (fun k => act2 W (Matrix.blockDiagonal t) x (k, j)) = act2 W (t j) fun i => x (i, j) := by
  funext k; simp [arithmeticAction_apply, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem map_stack_blockDiagonal [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (stack A).map (Matrix.blockDiagonal t) = stack fun j => (A j).map (t j) := by
  refine Sub.ext fun x => ⟨fun hx => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_map2.1 hx
    exact mem_pi2.2 fun j => mem_map2.2 ⟨_, mem_pi2.1 hy j, (arithmeticAction_blockDiagonal t y j).symm⟩
  choose y hy e using mem_pi2.1 h
  exact mem_map2.2 ⟨fun p => y p.2 p.1, mem_pi2.2 hy,
    funext fun p => (congrFun (arithmeticAction_blockDiagonal t _ p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem comap_stack_blockDiagonal [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (stack B).comap2 (Matrix.blockDiagonal t) = stack fun j => (B j).comap2 (t j) :=
  Sub.ext fun x => by simp only [mem_comap2, mem_pi2, arithmeticAction_blockDiagonal]

omit [Fintype κ] in
theorem arithmeticAction_mem_of_terms {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => act2 M.W t x k) ∈ V.1 := by
  convert V.1.sum_mem (t := Finset.univ) fun i _ => h i (mem_map2.2 ⟨_, hx i, rfl⟩) using 1
  funext; simp [arithmeticAction_apply, Finset.sum_apply]

end SubmoduleModel.Sub

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open SubmoduleModel SubmoduleModel.Sub

theorem sum_rel_le_rel_pow (U : M.toSubmoduleModel.Sub Unit) (V : J → M.toSubmoduleModel.Sub Unit) {X : M.toSubmoduleModel.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  classical
  let C (j : J) := (V j).comap2 (selectionMatrix R fun _ : Unit => j)
  let Y (s : Finset J) := U.pow J ⊓ s.inf C
  have key (s : Finset J) : ∑ j ∈ s, M.rel U (V j) ≤ M.rel (U.pow J) (Y s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hU : U ≤ (Y s).map (selectionMatrix R fun _ => a) := Sub.le_iff_pointwise.2 fun u hu => mem_map2.2
        ⟨Pi.single a (u ()), by
          simp only [Y, val_inf, val_finset_inf, Finset.inf_eq_iInf, Submodule.mem_inf,
            Submodule.mem_iInf]
          refine ⟨mem_step_iff_fixed.2 fun i => ?_, fun j hj => mem_comap_reindex.2 ?_⟩ <;>
            simp only [Pi.single_apply, Function.comp_def] <;> split_ifs with e
          exacts [hu, U.1.zero_mem, absurd (e ▸ hj) ha, (V j).1.zero_mem], by ext; simp⟩
      rw [Finset.sum_insert ha,
        show Y (insert a s) = Y s ⊓ C a by simp only [Y, Finset.inf_insert]; ac_rfl,
        M.rel_add inf_le_left inf_le_left, M.rel_refl (Y s), add_comm]
      exact add_le_add ih ((M.rel_mono_left hU _).trans_eq (M.rel_map_eq_rel_comap _ _ _))
  exact (key _).trans <| (M.rel_anti_right _ <| le_inf inf_le_left <| Finset.le_inf fun j _ =>
    inf_le_right.trans <| Sub.le_iff_pointwise.2 fun x hx => mem_comap_reindex.2 (h x hx j)).trans_eq
    (M.rel_refl _ _)

end MeasuredSystem

end AuxiliaryTheory
