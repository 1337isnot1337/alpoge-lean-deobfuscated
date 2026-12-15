/- Reading edition
Constructs expressions for matrix-generated joins and proves controlled approximation
results for matrix spans and convergence of shifted overlap in closed systems.
-/

module

public import P.Auxiliary.B.BlockSpansAndShiftedUnitJoins
public import P.Auxiliary.B.BlockExpressionEvaluation

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace BlockExpr
variable {R : Type} [CommRing R] {A : Type}

theorem exists_matrix_span_sup_expression {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → BlockExpr R A Unit)
    (B : BlockExpr R A ρ) : ∃ E : BlockExpr R A ρ, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
      E.eval U = SubmoduleModel.Sub.span_bounded_elements_eq_top v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold SubmoduleModel.Sub.span_bounded_elements_eq_top
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).blockSum E).map (fromCols (of fun j _ => v j i) 1) (isRightInvertible_fromCols_one _), fun M U => ?_⟩
    simp only [BlockExpr.eval]
    rw [SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2, hE, Finset.sup_insert, sup_assoc]
    rfl
end BlockExpr

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem isClosedGLB.unique2 {s : Set (T.Sub ι)} (h : T.isClosedGLB s S) (h' : T.isClosedGLB s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_tensor_pow_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.scale2 φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_sup_left]
  exact rel_ne_top_of_mem_lattice (joinShiftedUnit_mem_lattice φ hS) (shift_mem_lattice φ (T.base_mem_closed ι))

theorem tendsto_shiftOverlap_of_controlled {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toMeasuredSystem.ControlledApprox l A fun _ => T.joinShiftedUnit φ S) : Tendsto (fun t => T.shiftOverlap (A t) φ) l (𝓝 (T.shiftOverlap S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_tensor_pow_ne_top hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.scale2 φ (T.o.pow ι))) h) (fun t => T.rel_mono_left (le t) _)
    fun t => (T.rel_triangle _ (T.joinShiftedUnit φ S) _).trans_eq ?_
  rw [joinShiftedUnit, T.rel_sup_left]

theorem controlledApprox_matrix_span {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toMeasuredSystem.ControlledApprox l (A i) fun _ => T.joinShiftedUnit φ (B i)) :
    T.toMeasuredSystem.ControlledApprox l (fun t => SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => A i t) fun _ => T.joinShiftedUnit φ (SubmoduleModel.Sub.span_bounded_elements_eq_top v B) := by
  refine MeasuredSystem.ControlledApprox.finset_sup_left fun i hi => .of_eventually_le_tendsto_zero (h i) (.of_forall fun t => ?_)
  refine le_trans (T.rel_anti_right _ ?_) (T.rel_map_le (of fun j _ => v j i) _ _)
  rw [joinShiftedUnit, SubmoduleModel.Sub.map_sup2, ← shift_map φ _ base_pow_mem_closed]
  exact sup_le_sup (Finset.le_sup (f := fun i => SubmoduleModel.Sub.mapVector (fun j => v j i) (B i)) hi)
    ((shift_le_shift_iff φ (T.mapMem _ _ base_pow_mem_closed) base_pow_mem_closed).2 (SubmoduleModel.Sub.map_pow_le _ _))

theorem shiftOverlap_inf_pow_eq_rel_sub (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.shiftOverlap (T.o.pow ι ⊓ S) φ = (T.rel S (T.scale2 φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.scale2 φ (T.o.pow ι) ≤ T.o.pow ι := T.pow_le_pow_of_le φ hφ _ base_pow_mem_closed
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.scale2 φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.scale2 φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.rel_refl, T.rel_refl, e'] at e
  rw [e, ENNReal.toReal_add (rel_lowOne_ne_top hS) (rel_tensor_pow_ne_top ((T.C ι).inf_mem base_pow_mem_closed hS) φ), add_sub_cancel_left,
    shiftOverlap]
end Closed2

end AuxiliaryTheory
