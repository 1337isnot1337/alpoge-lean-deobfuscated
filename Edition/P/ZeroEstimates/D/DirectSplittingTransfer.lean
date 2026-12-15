/- Reading edition
Bounds any indexed submodule by the join of its coordinate projections, extends join
preservation of the transfer embedding to finite suprema, and shows direct splittings
descend via powers of a unit submodule.
-/

module
public import P.ZeroEstimates.D.DirectSplittingAndFactorSupport

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem sum_mem_finset_sup {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [DecidableEq κ]
    (p : κ → Submodule R W) (g : κ → W) (h : ∀ i, g i ∈ p i) (s : Finset κ) : ∑ i ∈ s, g i ∈ s.sup p := by
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sup_insert]
  exact Submodule.add_mem_sup (h i) ih

def coordInclusionMatrix (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) : Matrix κ Unit R :=
  Matrix.of fun k _ => if k = i then 1 else 0

theorem sub_le_sup_coord_projections {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : M.Sub κ) :
    A ≤ Finset.univ.sup fun i : κ => (A.map (selectionMatrix R fun _ : Unit => i)).map (coordInclusionMatrix R i) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise, SubmoduleModel.Sub.val_finset_sup]
  intro x hx
  have hx' : x = ∑ i, act2 M.W (coordInclusionMatrix R i) (act2 M.W (selectionMatrix R fun _ : Unit => i) x) := by
    funext k
    simp [act2, coordInclusionMatrix, arithmeticAction_selection_apply, Finset.sum_apply, ite_smul, selectionMatrix]
  rw [hx']
  refine sum_mem_finset_sup _ _ (fun i => ?_) _
  simp only [SubmoduleModel.Sub.val_map]
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)

namespace ScalarInvariantTransfer
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (actionData2 : ScalarInvariantTransfer T ω f)

theorem J_finset_sup {κ : Type} [Fintype κ] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (A : ι → actionData2.Q.toSubmoduleModel.Sub κ) : actionData2.J κ (s.sup A) = s.sup fun i => actionData2.J κ (A i) := by
  refine Finset.induction_on s (by simp [actionData2.J_bot]) ?_
  intro i s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, actionData2.J_sup, ih]

def unitSubmodule2 (B : DirectSplitting T ω f) : actionData2.Q.toSubmoduleModel.Sub Unit := actionData2.invJ (B.u Unit)

theorem J_directSplitting_unit (B : DirectSplitting T ω f) : actionData2.J Unit (actionData2.unitSubmodule2 B) = B.u Unit :=
  actionData2.J_invJ (B.bounded_images_form_sublattice Unit)

theorem J_directSplitting_pow (B : DirectSplitting T ω f) (κ : Type) [Fintype κ] :
    actionData2.J κ ((actionData2.unitSubmodule2 B).pow κ) = B.u κ := by
  classical
  apply le_antisymm
  · calc actionData2.J κ ((actionData2.unitSubmodule2 B).pow κ) ≤ actionData2.J κ (Finset.univ.sup fun i : κ =>
          (((actionData2.unitSubmodule2 B).pow κ).map (selectionMatrix ℤ fun _ : Unit => i)).map (coordInclusionMatrix ℤ i)) :=
          (actionData2.J κ).monotone (sub_le_sup_coord_projections _)
      _ ≤ B.u κ := by
        rw [actionData2.J_finset_sup]
        refine Finset.sup_le fun i _ => ?_
        rw [actionData2.actOn2]
        have h1 : actionData2.J Unit (((actionData2.unitSubmodule2 B).pow κ).map (selectionMatrix ℤ fun _ : Unit => i)) ≤ B.u Unit := by
          rw [← actionData2.J_directSplitting_unit B]
          refine (actionData2.J Unit).monotone ?_
          rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.pow_eq_finset_inf_comap]
          exact Finset.inf_le (Finset.mem_univ i)
        exact (SubmoduleModel.Sub.map_mono2 _ h1 : regMap T ω _ _ ≤ regMap T ω _ _).trans (B.op _)
  · have hX := actionData2.J_invJ (B.bounded_images_form_sublattice κ)
    rw [← hX]
    refine (actionData2.J κ).monotone ?_
    rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap]
    refine Finset.le_inf fun i _ => ?_
    rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, ← (actionData2.J Unit).le_iff_le, actionData2.actOn2, hX, actionData2.J_directSplitting_unit]
    exact B.op _

end ScalarInvariantTransfer

end ZeroEstimates.Field
