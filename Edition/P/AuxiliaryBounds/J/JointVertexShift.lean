/- Reading edition
Shows that evaluating the joint vertex submodule at (0,1) after raising the level by one
and degree by the total step size gives the same image as before.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.AuxiliaryBounds.S.SylvesterBlockVertexSubmodules

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace ExpansionMatrix
namespace JointVertexShift
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem evalRow_jointVertexSub_level_shift (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.StepSandwich E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : L), (1 : L)) (e + ∑ v, s v)) (jointVertexSub E s (n + 1) (e + ∑ v, s v)) =
      SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : L), (1 : L)) e) (jointVertexSub E s n e) := by
  have he0 : 0 < e := by omega
  have hSumPos : 0 < e + ∑ v, s v := by omega
  have hc := SylvesterBlock.jointLinearProduct_coeff_zero_ne E h₀ (s := s)
  apply le_antisymm
  · rw [← SylvesterBlock.map_sylvesterBlock_blockSum E h₀ hW n he, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
    intro z hz
    rw [SubmoduleModel.Sub.mem_prod2] at hz
    rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_mul_apply, SylvesterBlock.action_sylvesterBlock_split, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [SylvesterBlock.arithmeticAction_evalRow_const hSumPos, SylvesterBlock.arithmeticAction_multMatrix_coeff _ he0 hSumPos]
      refine SubmoduleModel.Sub.mem_map2.2 ⟨(SylvesterBlock.jointLinearProduct E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, SylvesterBlock.arithmeticAction_evalRow_const he0]
      funext u
      simp
    · have hy := SylvesterBlock.mem_prev_of_mem_step E hW n p ((LocalModels.mem_sigmaTensor_iff _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((ZeroEstimates.SlotMatrix.blockPoly s e (SylvesterBlock.vertexRow E) p).coeff 0)
        (SubmoduleModel.Sub.le_iff_pointwise.1 (SylvesterBlock.step_le_map_evalRow E h₀ hW n he) hy)
      rw [SylvesterBlock.arithmeticAction_evalRow_const hSumPos]
      convert hm using 1
      funext u
      simp [SylvesterBlock.coeffVector6]
  · rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [SubmoduleModel.Sub.mem_comap2]
    have h1 := hx
    rw [← SylvesterBlock.comap_joint_sub_eq E s n e] at h1
    refine SubmoduleModel.Sub.mem_map2.2 ⟨((SylvesterBlock.jointLinearProduct E s).coeff 0)⁻¹ •
        act2 h.W.M.W (LocalModels.multMatrix (SylvesterBlock.jointLinearProduct E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (SubmoduleModel.Sub.mem_comap2.1 h1), ?_⟩
    rw [map_smul, SylvesterBlock.arithmeticAction_evalRow_const hSumPos, SylvesterBlock.arithmeticAction_evalRow_const he0,
      SylvesterBlock.arithmeticAction_multMatrix_coeff _ he0 hSumPos]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end JointVertexShift
end ExpansionMatrix
end ZeroEstimates.Field
