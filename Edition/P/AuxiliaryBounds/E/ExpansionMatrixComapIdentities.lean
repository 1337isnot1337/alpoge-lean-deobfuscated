/- Reading edition
Proves pullback identities for vertex symmetric-power subobjects of expansion data under
shift matrices and multiplication by powers of X, and that shift comaps lower the exponent
of joint vertex subobjects.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.ZeroEstimates.S.ShiftMatrixComapsOfFiltrationSteps
import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities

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
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem comap_shiftMatrix_vertexSymPowSub2 (E : h.ExpansionData k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : L}
    (hNonzero : α * E.g v 0 1 ≠ β * E.g v 0 0) :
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
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm hNonzero))
  show SubmoduleModel.Sub.comap2 _ (SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) (e + 1)) (shiftedStepSpace (E.z v) a (e + 1))) =
    SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) e) (shiftedStepSpace (E.z v) a e)
  rw [comap_shift_map_sym_pow hg, comap_shift_step_of_beta_ne_zero _ _ _ _ hb]

open Polynomial in
theorem comap_multMatrix_X_pow (E : h.ExpansionData k) (v : Fin k) (hWitness : E.g v 0 1 ≠ 0) (a : ℤ) (i : ℕ) :
    ∀ m e : ℕ, m + i = e →
      SubmoduleModel.Sub.comap2 (LocalModels.multMatrix (X ^ i : L[X]) m e) (vertexSymPowSub E v a e) = vertexSymPowSub E v a m := by
  induction i with
  | zero =>
    intro m e hmError
    subst hmError
    simp [LocalModels.Truncation.mulMatrix_one]
  | succ i ih =>
    intro m e hmError
    subst hmError
    have hp : (X : L[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← LocalModels.Truncation.mulMatrix_mul_mulMatrix (X ^ i) hp, ← SubmoduleModel.Sub.comap_comap2,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : LocalModels.multMatrix (X : L[X]) m (m + 1) = LocalModels.shiftMatrix (1 : L) 0 m := by
      rw [LocalModels.shiftMatrix_eq_multMatrix]; simp
    rw [hl]
    exact comap_shiftMatrix_vertexSymPowSub2 E v a m (by simpa using hWitness)

open Polynomial in
theorem shiftComap_jointVertexSub (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (s : Fin k → ℕ) (n : ℤ) {e i : ℕ} (hi : i ≤ e) :
    shiftComap h i (jointVertexSub E s n e) = jointVertexSub E s n (e - i) := by
  have hc : (toF (LocalModels.multMatrix (X ^ i : (𝓞 L)[X]) (e - i) e) : Matrix (Fin e) (Fin (e - i)) L) =
      LocalModels.multMatrix (X ^ i : L[X]) (e - i) e := by
    change (LocalModels.multMatrix (X ^ i : (𝓞 L)[X]) (e - i) e).map (algebraMap (𝓞 L) L) = _
    rw [LocalModels.map_multMatrix]
    simp
  unfold shiftComap jointVertexSub
  rw [hc, FiniteRankModel.comap_iInf2]
  refine iInf_congr fun v => ?_
  have hWitness : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [LocalModels.Data2.ratio_scalar_descends] using this
  exact comap_multMatrix_X_pow E v hWitness _ i (e - i) e (Nat.sub_add_cancel hi)

end ExpansionMatrix
end ZeroEstimates.Field
