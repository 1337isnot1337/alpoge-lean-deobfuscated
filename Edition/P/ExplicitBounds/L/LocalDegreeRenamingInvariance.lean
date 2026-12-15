/- Reading edition
Proves that simultaneous finite renaming preserves local heights, adjusted degrees, the
local vector pairing and the weighted sum of shifted relations.
-/

import P.ExplicitBounds.L.LocalDegreeEstimateStatements
import P.Auxiliary.C.ClosedSystemIsometricGroupActions
import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

section WittSection
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) (g : Γ)

private theorem height_at_action_eq {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.heightAt (a.app g S) (a.app g n) = T.heightAt S n := by
  unfold Closed2.heightAt Closed2.stepIndex
  congr 1
  funext φ
  simp only [SubmoduleModel.Sub.pow_unit]
  have hp := T.tensorPow_mem (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.scale2 g (-φ) S hS, ← a.inf2 g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]

private theorem finset_sup_action_and_mem {α : Type} (s : Finset α) (f : α → T.Sub Unit)
    (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.map_const_bot g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

private theorem join_shifted_unit_action (φ : ℝ) {S : T.Sub Unit} (hS : S ∈ T.C Unit) :
    T.joinShiftedUnit φ (a.app g S) = a.app g (T.joinShiftedUnit φ S) := by
  unfold Closed2.joinShiftedUnit
  rw [a.sup g _ hS _ (T.tensorPow_mem _ _ Closed2.base_pow_mem_closed), a.app_tensorPow_base]

end WittSection

private theorem frobenius_lift_mem_cone (A : ArithmeticModel) (q : Nat.Primes) (S : A.M.Sub Unit) :
    A.transferMap q S ∈ (A.pl q).T.C Unit :=
  (A.pure2 q S).1.1

private theorem local_height_rename (A : ArithmeticModel) (q : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (n : A.X q)
    (S : A.M.Sub Unit) : A.localHeight q (renameSubobject A g S) (g • n) = A.localHeight q S n := by
  unfold ArithmeticModel.localHeight renameSubobject
  rw [← A.actionCompat q g Unit S]
  exact height_at_action_eq (A.localAction q) g (frobenius_lift_mem_cone A q S) ((A.pl q).T.baseLe Unit n.pt.2)

private theorem map_vector_rename (A : ArithmeticModel) (q : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (y z : A.M.F) :
    A.mapVector q (A.toEquivariantModel.modularAction g y) (A.toEquivariantModel.modularAction g z) = A.mapVector q y z := by
  unfold ArithmeticModel.mapVector
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toEquivariantModel.actOn_add]
  simp only [EquivariantModel.actOn_step, ← map_inf, ← A.actionCompat q g Unit]
  have h := finset_sup_action_and_mem (A.localAction q) g s (fun a => A.transferMap q (y.step a ⊓ z.step (c - a)))
    fun _ => frobenius_lift_mem_cone A q _
  rw [h.1, (A.localAction q).rel g _ (frobenius_lift_mem_cone A q _) _ h.2]

theorem renaming_invariance : RenamingInvariance2 := by
  intro A d q g n
  refine ⟨local_height_rename A q g n, fun S hS => ?_, fun y hy => ?_, map_vector_rename A q g⟩
  · rw [adjustedDegree3, adjustedDegree3, local_height_rename, renameSubobject, d.act g S hS]
  · rw [adjustedFiltrationDegree, adjustedFiltrationDegree, d.D_modularAction g hy, (A.placeData_actOn q g y y n).2]

private theorem local_shifted_relation_rename (A : ArithmeticModel) (ℓ : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (φ : ℝ)
    (U U' : A.M.Sub Unit) :
    LocalRelations.localShiftedRel ℓ φ (renameSubobject A g U) (renameSubobject A g U') =
      LocalRelations.localShiftedRel ℓ φ U U' := by
  have hU' := frobenius_lift_mem_cone A ℓ U'
  have hW : (A.pl ℓ).T.joinShiftedUnit φ (A.transferMap ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.tensorPow_mem _ _ Closed2.base_pow_mem_closed)
  unfold LocalRelations.localShiftedRel renameSubobject
  rw [← A.actionCompat ℓ g Unit U, ← A.actionCompat ℓ g Unit U', join_shifted_unit_action (A.localAction ℓ) g φ hU',
    (A.localAction ℓ).rel g _ (frobenius_lift_mem_cone A ℓ U) _ hW]

theorem shifted_relation_invariance : ShiftedRelationInvariance := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [local_shifted_relation_rename]

end ArithBounds.LocalDegreeBounds
