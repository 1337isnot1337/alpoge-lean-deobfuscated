/- Reading edition
Shows sigma tensors of submodules respect reindexing, disjoint sums, unit and empty index
types. By induction over Fin n it proves the normalized degree score is additive over any
finite family of generated submodules.
-/

module
public import P.AuxiliaryBounds.F.FrobeniusFamilyScoreInvariance
import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
import P.Auxiliary.G.GradedProductCompatibility

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace SigmaTensorScore

section Lattice
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem arithmeticAction_permMatrix {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (x : α → M.W) :
    act2 M.W (equivMatrix K e) x = x ∘ e.symm := by
  funext k
  rw [arithmeticAction_apply, Finset.sum_eq_single (e.symm k)]
  · simp [equivMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [equivMatrix, this]
  · simp

theorem sigmaTensor_reindex {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (U : β → M.Sub Unit) :
    (LocalModels.productSub (U ∘ e)).map (equivMatrix K e) = LocalModels.productSub U := by
  ext y
  rw [SubmoduleModel.Sub.mem_map2, LocalModels.mem_sigmaTensor_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    rw [LocalModels.mem_sigmaTensor_iff] at hx
    have := hx (e.symm j)
    simpa [arithmeticAction_permMatrix] using this
  · intro hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [LocalModels.mem_sigmaTensor_iff]
      intro a
      simpa using hy (e a)
    · rw [arithmeticAction_permMatrix]
      funext k
      simp

theorem sigmaTensor_sum_elim2 {α β : Type} [Fintype α] [Fintype β] (U : α → M.Sub Unit) (V : β → M.Sub Unit) :
    LocalModels.productSub (Sum.elim U V) = (LocalModels.productSub U).blockSum (LocalModels.productSub V) := by
  ext x
  rw [LocalModels.mem_sigmaTensor_iff, SubmoduleModel.Sub.mem_prod2, LocalModels.mem_sigmaTensor_iff, LocalModels.mem_sigmaTensor_iff]
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨h, h'⟩ (a | b)
    · exact h a
    · exact h' b

theorem sigmaTensor_unit (V : Unit → M.Sub Unit) : LocalModels.productSub V = V () := by
  ext x
  rw [LocalModels.mem_sigmaTensor_iff]
  constructor
  · intro h
    have hx : (fun _ : Unit => x ()) = x := by funext u; rfl
    simpa [hx] using h ()
  · intro h u
    have hx : (fun _ : Unit => x u) = x := by funext v; rfl
    rw [hx]
    exact h

theorem sigmaTensor_empty {α : Type} [Fintype α] [IsEmpty α] (U : α → M.Sub Unit) : LocalModels.productSub U = ⊥ := by
  ext x
  have hx : x = 0 := funext fun a => isEmptyElim a
  subst hx
  simp only [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, iff_true]
  exact Submodule.zero_mem _

end Lattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem generated_sigmaTensor {α : Type} [Fintype α] (U : α → h.W.M.Sub Unit) (hU : ∀ j, h.W.Generated (U j)) :
    h.W.Generated (LocalModels.productSub U) :=
  LocalModels.FiltrationTheory2.generated_sigma_tensor2 hU

theorem score_bot2 {α : Type} [Fintype α] : h.normalizedDegreeScore (⊥ : h.W.M.Sub α) = 0 := by
  unfold Ext.normalizedDegreeScore
  rw [map_bot, h.deg.deg_bot, zero_div]

def scoreAdditive (α : Type) [Fintype α] : Prop :=
  ∀ U : α → h.W.M.Sub Unit, (∀ j, h.W.Generated (U j)) → h.normalizedDegreeScore (LocalModels.productSub U) = ∑ j, h.normalizedDegreeScore (U j)

theorem scoreAdditive_of_isEmpty {α : Type} [Fintype α] [IsEmpty α] : scoreAdditive h α := by
  intro U _
  rw [sigmaTensor_empty, score_bot2, Finset.univ_eq_empty, Finset.sum_empty]

theorem scoreAdditive_unit : scoreAdditive h Unit := by
  intro U _
  rw [sigmaTensor_unit, Fintype.sum_unique]

theorem scoreAdditive_sum {α β : Type} [Fintype α] [Fintype β] (ha : scoreAdditive h α) (hb : scoreAdditive h β) :
    scoreAdditive h (α ⊕ β) := by
  intro U hU
  have hw1 := generated_sigmaTensor h (U ∘ Sum.inl) fun j => hU _
  have hRightScore := generated_sigmaTensor h (U ∘ Sum.inr) fun j => hU _
  calc h.normalizedDegreeScore (LocalModels.productSub U) = h.normalizedDegreeScore ((LocalModels.productSub (U ∘ Sum.inl)).blockSum (LocalModels.productSub (U ∘ Sum.inr))) := by
        rw [← sigmaTensor_sum_elim2, Sum.elim_comp_inl_inr]
    _ = ∑ a, h.normalizedDegreeScore (U (.inl a)) + ∑ b, h.normalizedDegreeScore (U (.inr b)) := by
        classical
        rw [Ext.score_blockSum h _ _ hw1 hRightScore, ha (U ∘ Sum.inl) fun j => hU _, hb (U ∘ Sum.inr) fun j => hU _]
        rfl
    _ = ∑ j, h.normalizedDegreeScore (U j) := (Fintype.sum_sum_type fun j => h.normalizedDegreeScore (U j)).symm

theorem scoreAdditive_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (ha : scoreAdditive h α) :
    scoreAdditive h β := by
  intro U hU
  classical
  have hw := generated_sigmaTensor h (U ∘ e) fun j => hU _
  calc h.normalizedDegreeScore (LocalModels.productSub U) = h.normalizedDegreeScore ((LocalModels.productSub (U ∘ e)).map (equivMatrix L e)) := by rw [sigmaTensor_reindex]
    _ = h.normalizedDegreeScore (LocalModels.productSub (U ∘ e)) := Ext.score_map_equiv h e _ hw
    _ = ∑ a, h.normalizedDegreeScore (U (e a)) := ha (U ∘ e) fun j => hU _
    _ = ∑ b, h.normalizedDegreeScore (U b) := Equiv.sum_comp e (fun b => h.normalizedDegreeScore (U b))

theorem scoreAdditive_fin : ∀ n : ℕ, scoreAdditive h (Fin n)
  | 0 => scoreAdditive_of_isEmpty h
  | n + 1 => scoreAdditive_equiv h ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)
      (scoreAdditive_sum h (scoreAdditive_fin n) (scoreAdditive_unit h))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem score_sigmaTensor_eq_sum (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.Generated (U j)) :
    h.normalizedDegreeScore (LocalModels.productSub U) = ∑ j, h.normalizedDegreeScore (U j) :=
  scoreAdditive_equiv h (Fintype.equivFin κ).symm (scoreAdditive_fin h _) U hU

end SigmaTensorScore
end ZeroEstimates.Field
