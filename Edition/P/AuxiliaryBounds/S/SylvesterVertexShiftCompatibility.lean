/- Reading edition
Shows that pulling back the vertex symmetric-power submodule along a shift matrix lowers
its indices by one, and that pushing forward along any shift matrix lands inside the next
degree.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.ZeroEstimates.S.ShiftMatrixComapsOfFiltrationSteps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
open AuxiliaryTheory MetricCone PrimeCoordinates

theorem comap_shiftMatrix_vertexSymPowSub {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) (v : Fin k) (a : ℤ) (e : ℕ) :
    SubmoduleModel.Sub.comap2 (LocalModels.shiftMatrix (E.g v 0 0) (E.g v 0 1) e) (vertexSymPowSub E v (a + 1) (e + 1)) = vertexSymPowSub E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have hMulInvZeroZero : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hMulInvZeroOne : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show SubmoduleModel.Sub.comap2 _ (SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) (e + 1)) (shiftedStepSpace (E.z v) (a + 1) (e + 1))) =
    SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) e) (shiftedStepSpace (E.z v) a e)
  rw [comap_shift_map_sym_pow hg, hMulInvZeroZero, hMulInvZeroOne, comap_shift_one_zero_step_succ]

theorem map_shiftMatrix_vertexSymPowSub_le {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : L) :
    SubmoduleModel.Sub.map (LocalModels.shiftMatrix α β e) (vertexSymPowSub E v a e) ≤ vertexSymPowSub E v a (e + 1) := by
  have hg := E.det v
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2]
  show SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) e) (shiftedStepSpace (E.z v) a e) ≤
    SubmoduleModel.Sub.comap2 _ (SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) (e + 1)) (shiftedStepSpace (E.z v) a (e + 1)))
  rw [comap_shift_map_sym_pow hg]
  exact SubmoduleModel.Sub.map_mono2 _ (shifted_step_space_le_comap_shift _ _ _ _ _)

end ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
