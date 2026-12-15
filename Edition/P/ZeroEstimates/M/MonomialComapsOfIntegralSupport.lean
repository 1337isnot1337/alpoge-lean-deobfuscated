/- Reading edition
Shows that pulling graded support conditions back along multiplication by Xⁱ lowers the
degree by i under the stated chart and adaptedness hypotheses.
-/

module

public import P.ZeroEstimates.S.ShiftMatrixComapAndMapOnGradedSteps
public import P.ZeroEstimates.C.CoordinateSplitCellDegrees
import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

open Polynomial in
theorem comap_mul_X_pow_support_condition {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (v : Fin k) (hWitness : E.g v 0 1 ≠ 0)
    (a : ℤ) (i : ℕ) : ∀ m e : ℕ, m + i = e →
      SubmoduleModel.Sub.comap2 (LocalModels.multMatrix (X ^ i : ℚ[X]) m e) (vertexSymPowSub E v a e) = vertexSymPowSub E v a m := by
  induction i with
  | zero =>
    intro m e h
    subst h
    simp [LocalModels.Truncation.mulMatrix_one]
  | succ i ih =>
    intro m e h
    subst h
    have hp : (X : ℚ[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← LocalModels.Truncation.mulMatrix_mul_mulMatrix (X ^ i) hp, ← SubmoduleModel.Sub.comap_comap2,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : LocalModels.multMatrix (X : ℚ[X]) m (m + 1) = LocalModels.shiftMatrix (1 : ℚ) 0 m := by
      rw [LocalModels.shiftMatrix_eq_multMatrix]; simp
    rw [hl]
    exact comap_shift_matrix_of_nonparallel E v a m (by simpa using hWitness)

open Polynomial in
theorem shift_level_eq_sub {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) (s : Fin k → ℕ) (n : ℤ)
    {e i : ℕ} (hi : i ≤ e) : truncateSub i (jointVertexSub E s n e) = jointVertexSub E s n (e - i) := by
  have hc : intMatrixCast ℚ (LocalModels.multMatrix (X ^ i : ℤ[X]) (e - i) e) = LocalModels.multMatrix (X ^ i : ℚ[X]) (e - i) e := by
    change (LocalModels.multMatrix (X ^ i : ℤ[X]) (e - i) e).map (Int.castRingHom ℚ) = _
    rw [LocalModels.map_multMatrix]
    simp
  unfold truncateSub jointVertexSub
  rw [hc, FiniteRankModel.comap_iInf2]
  refine iInf_congr fun v => ?_
  have hWitness : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [LocalModels.Data2.ratio_scalar_descends] using this
  exact comap_mul_X_pow_support_condition E v hWitness _ i (e - i) e (Nat.sub_add_cancel hi)

end ZeroEstimates
