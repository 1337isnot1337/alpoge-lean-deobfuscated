/- Reading edition
Builds an index equivalence splitting doubled digit positions into three ranges, showing
the doubled signed digit subspace is a block sum of bottom, the original subspace, and
top.
-/

module

public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter.DoublingDecomposition

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone ZetaTheory.GridApproximation.Scatter
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def doublingIndexEquiv (k b : ℕ) : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring)))))

theorem doublingIndexEquiv_inl {k b : ℕ} (v : Fin k) (i : Fin b) :
    doublingIndexEquiv k b (Sum.inl (v, i)) = (v, ⟨i, by omega⟩) :=
  Prod.ext (by simp [doublingIndexEquiv]) (Fin.ext (by simp [doublingIndexEquiv]))

theorem doublingIndexEquiv_inr_inl {k b : ℕ} (v : Fin k) (j : Fin (2 * b)) :
    doublingIndexEquiv k b (Sum.inr (Sum.inl (v, j))) = (v, ⟨b + j, by omega⟩) :=
  Prod.ext (by simp [doublingIndexEquiv]) (Fin.ext (by simp [doublingIndexEquiv]))

theorem doublingIndexEquiv_inr_inr {k b : ℕ} (v : Fin k) (j : Fin b) :
    doublingIndexEquiv k b (Sum.inr (Sum.inr (v, j))) = (v, ⟨b + (2 * b + j), by omega⟩) :=
  Prod.ext (by simp [doublingIndexEquiv]) (Fin.ext (by simp [doublingIndexEquiv]))

theorem signedDigit_double_eq_blockSum {k : ℕ} (u : Fin k → h.W.M.F) (b : ℕ) (hu : ∀ v, LocalModels.IsIntegerStep (u v) b) :
    ∃ σ : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)),
      stepTensor2 h u (2 * b) =
        ((⊥ : h.W.M.Sub (Fin k × Fin b)).blockSum ((stepTensor2 h u b).blockSum (⊤ : h.W.M.Sub (Fin k × Fin b)))).map
          (equivMatrix L σ) := by
  refine ⟨doublingIndexEquiv k b, ?_⟩
  have hbot : ∀ (v : Fin k) (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ (v : Fin k) (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hmid : ∀ j : ℕ, ((2 * b : ℕ) : ℝ) - ((b + j : ℕ) : ℝ) = (b : ℝ) - (j : ℝ) := fun j => by
    push_cast; ring
  rw [BlockSum2.equivMatrix_eq_selectionMatrix_symm]
  ext x
  rw [SubmoduleModel.Sub.mem_map_reindex]
  unfold stepTensor2
  constructor
  · intro hx
    rw [LocalModels.mem_sigmaTensor_iff] at hx
    refine ⟨x ∘ doublingIndexEquiv k b, ?_, by ext p; simp⟩
    rw [SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_prod2]
    refine ⟨?_, ?_, ?_⟩
    · rw [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot]
      funext ⟨v, i⟩
      have hxi := hx (doublingIndexEquiv k b (Sum.inl (v, i)))
      rw [doublingIndexEquiv_inl] at hxi
      rw [hbot v _ (by have := i.isLt; push_cast; linarith [(by exact_mod_cast this : (i : ℝ) + 1 ≤ b)]),
        SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at hxi
      exact congrFun hxi ()
    · rw [LocalModels.mem_sigmaTensor_iff]
      rintro ⟨v, j⟩
      have hxj := hx (doublingIndexEquiv k b (Sum.inr (Sum.inl (v, j))))
      rw [doublingIndexEquiv_inr_inl] at hxj
      simp only at hxj
      rw [hmid] at hxj
      simpa [doublingIndexEquiv_inr_inl] using hxj
    · rw [SubmoduleModel.Sub.val_top]
      exact Submodule.mem_top
  · rintro ⟨y, hy, rfl⟩
    rw [SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, LocalModels.mem_sigmaTensor_iff] at hy
    obtain ⟨hy0, hy1, -⟩ := hy
    rw [LocalModels.mem_sigmaTensor_iff]
    intro p
    rcases hs : (doublingIndexEquiv k b).symm p with ⟨v, i⟩ | ⟨v, j⟩ | ⟨v, j⟩
    · have hp : p = doublingIndexEquiv k b (Sum.inl (v, i)) := (Equiv.symm_apply_eq _).mp hs
      have h0 : y (Sum.inl (v, i)) = 0 := congrFun hy0 (v, i)
      simp only [Function.comp_apply, hs, h0]
      exact Submodule.zero_mem _
    · have hp : p = doublingIndexEquiv k b (Sum.inr (Sum.inl (v, j))) := (Equiv.symm_apply_eq _).mp hs
      have h1 := hy1 (v, j)
      simp only [Function.comp_apply, hs]
      rw [hp, doublingIndexEquiv_inr_inl]
      simp only
      rw [hmid]
      exact h1
    · have hp : p = doublingIndexEquiv k b (Sum.inr (Sum.inr (v, j))) := (Equiv.symm_apply_eq _).mp hs
      simp only [Function.comp_apply, hs]
      rw [hp, doublingIndexEquiv_inr_inr]
      simp only
      rw [htop v _ (by push_cast; linarith), SubmoduleModel.Sub.val_top]
      exact Submodule.mem_top

end ZetaTheory.GridApproximation.Scatter.DoublingDecomposition
