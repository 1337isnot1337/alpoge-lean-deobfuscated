/- Reading edition
Characterizes pullbacks and pushforwards of graded filtration-step submodules under
bidiagonal shift matrices, showing how the step index shifts in the aligned direction and
stays fixed in transverse directions.
-/

module

public import P.ZeroEstimates.S.ShiftChainSubmoduleConstruction
public import P.ZeroEstimates.S.ShiftMatrixComapsOfFiltrationSteps

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

theorem comap_shift_matrix_succ_eq {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (v : Fin k) (a : ℤ) (e : ℕ) :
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

theorem comap_shift_matrix_of_nonparallel {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : ℚ}
    (h : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    SubmoduleModel.Sub.comap2 (LocalModels.shiftMatrix α β e) (vertexSymPowSub E v a (e + 1)) = vertexSymPowSub E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have hMatrixEq : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [hMatrixEq]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm h))
  show SubmoduleModel.Sub.comap2 _ (SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) (e + 1)) (shiftedStepSpace (E.z v) a (e + 1))) =
    SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) e) (shiftedStepSpace (E.z v) a e)
  rw [comap_shift_map_sym_pow hg, comap_shift_step_of_beta_ne_zero _ _ _ _ hb]

theorem map_shift_matrix_le_succ {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : ℚ) :
    SubmoduleModel.Sub.map (LocalModels.shiftMatrix α β e) (vertexSymPowSub E v a e) ≤ vertexSymPowSub E v a (e + 1) := by
  have hg := E.det v
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2]
  show SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) e) (shiftedStepSpace (E.z v) a e) ≤
    SubmoduleModel.Sub.comap2 _ (SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) (e + 1)) (shiftedStepSpace (E.z v) a (e + 1)))
  rw [comap_shift_map_sym_pow hg]
  exact SubmoduleModel.Sub.map_mono2 _ (shifted_step_space_le_comap_shift _ _ _ _ _)

end ZeroEstimates
