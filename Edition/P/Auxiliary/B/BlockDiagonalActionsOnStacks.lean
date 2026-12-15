/- Reading edition
Computes images and preimages of stacked submodules under block diagonal matrices and
bounds a measured system’s relative value using coordinate constraints.
-/

module

public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

theorem arithmeticAction_blockDiagonal {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => act2 W (Matrix.blockDiagonal t) x (k, j)) = act2 W (t j) fun i => x (i, j) := by
  funext k
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem map_stack_blockDiagonal [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (stack A).map (Matrix.blockDiagonal t) = stack fun j => (A j).map (t j) := by
  refine ext2 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_pi2.2 fun j => ⟨_, mem_pi2.1 hx j, (arithmeticAction_blockDiagonal t x j).symm⟩
  · choose x hx e using mem_pi2.1 hy
    refine ⟨fun p => x p.2 p.1, mem_pi2.2 hx, funext fun p => ?_⟩
    exact (congrFun (arithmeticAction_blockDiagonal t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem comap_stack_blockDiagonal [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (stack B).comap2 (Matrix.blockDiagonal t) = stack fun j => (B j).comap2 (t j) :=
  ext2 fun x => by simp only [mem_comap2, mem_pi2, arithmeticAction_blockDiagonal]

omit [Fintype κ] in
theorem arithmeticAction_mem_of_terms {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => act2 M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => act2 M.W t x k) = ∑ i, act2 M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [arithmeticAction_apply]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end SubmoduleModel.Sub

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open SubmoduleModel SubmoduleModel.Sub

theorem sum_rel_le_rel_pow (U : M.toSubmoduleModel.Sub Unit) (V : J → M.toSubmoduleModel.Sub Unit) {X : M.toSubmoduleModel.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.rel_stack fun _ => U]
  refine le_trans ?_ (M.rel_map_le (coordinateMatrix R (Prod.snd : Unit × J → J)) _ _)
  refine (M.rel_mono_left (fun y hy => ?_) _).trans (M.rel_anti_right _ ?_)
  · exact ⟨fun j => y ((), j), mem_step_iff_fixed.2 (mem_pi2.1 hy), coordinateMatrix_action _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [coordinateMatrix_action]
    exact mem_pi2.2 (h x hx)
end MeasuredSystem

end AuxiliaryTheory
