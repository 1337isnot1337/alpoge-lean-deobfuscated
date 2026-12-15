/- Reading edition
Identifies the torus conjugate subspace with a joint vertex subspace and computes its cell
closures, so the generic fibre height is bounded by the negative rounded score plus
C·R·log(2R).
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.T.TriangularPresentationMatrix
public import P.Zeta.T.TorusConjugateMatrixBounds
public import P.ZeroEstimates.C.CoordinateSplittingDegreeBounds
public import P.ZeroEstimates.E.ExpansionComapDegreeShift
public import P.ZeroEstimates.I.IntegerStepGenericFiberAndHeight
public import P.ZeroEstimates.R.RescaledGenericFiberSteps
public import P.ZeroEstimates.G.GenericFiberHeightStepSum
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone

namespace GaloisData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) {k : ℕ}

theorem torusConjugate_eq_jointVertexSub (E : h.ExpansionData k) (R : ℕ) (hz : ∀ v, LocalModels.IsIntegerStep (E.z v) R) :
    indicatorWeight h E E.z R = CellComplex.jointVertexSub E (fun _ => 1) (R : ℤ) (expansionSize k R) := by
  rw [torusConjugate_eq_iInf_branch h E E.z R hz]
  simp only [CellComplex.jointVertexSub, CellComplex.vertexSymPowSub, localBranchSub, Nat.cast_one, mul_one]

theorem generated_roundedGamma (E : h.ExpansionData k) (R : ℕ) (hz : ∀ v, LocalModels.IsIntegerStep (E.z v) R) : h.W.Generated (expansionComap h E E.z R) := by
  have hw : h.W.Generated (indicatorWeight h E E.z R) := by
    rw [torusConjugate_eq_jointVertexSub h E R hz]
    exact CellComplex.jointVertexSub_generated E _ _ _
  unfold expansionComap
  exact SubmoduleModel.Generated.comap _ hw

theorem cellClosure_jointVertexSub_eq_step (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (R : ℕ)
    (hz : ∀ v, LocalModels.IsIntegerStep (E.z v) (R * (fun _ : Fin k => 1) v)) {r i : ℕ} (hi : i < r) :
    CellComplex.cellClosure h i (CellComplex.jointVertexSub E (fun _ => 1) (R : ℤ) r) =
      (E.eval2 (0, 1)).step (((k * R : ℕ) : ℝ) - ((r - 1 - i : ℕ) : ℝ)) := by
  have hte := CellComplex.shiftComap_jointVertexSub E h₀ (fun _ => 1) (R : ℤ) (e := r) (i := i) hi.le
  have hf := CellComplex.LocalAnalytic.genericFiber_step_eq_map_jointVertexSub E h₀ (fun _ => 1) R hz (r - 1 - i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hf
  rw [mul_comm R k] at hf
  have hr : r - 1 - i + 1 = r - i := by omega
  rw [hr] at hf
  rw [hf]
  simp only [CellComplex.cellClosure, hte, CellComplex.coordMatrix_eq_evalRow]

theorem sum_score_cellClosure_eq_neg_height (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (R : ℕ) (hz : ∀ v, LocalModels.IsIntegerStep (E.z v) R) :
    ∑ i ∈ Finset.range (expansionSize k R), h.normalizedDegreeScore (CellComplex.cellClosure h i (expansionComap h E E.z R)) = -h.integratedScore (E.eval2 (0, 1)) := by
  let E' : h.ExpansionData k := { E with R := fun _ => R, int := hz }
  have h₀' : E'.IsAdapted (0, 1) := h₀
  have hFiberEq : E'.eval2 (0, 1) = E.eval2 (0, 1) := CellComplex.LocalAnalytic.generic_fiber_with_radii_eq E (fun _ => R) hz h₀
  have hScaleEq : E'.degree2 = k * R := by simp [E', LocalModels.Data2.degree2]
  have hFiberApply := EnergyEstimates.height_generic_fiber_eq_step_sum h E' (p := ((0 : L), (1 : L))) (by simp)
  rw [LocalModels.Data2.supportFiltration_eval_of_adapted E'.toData2 h₀', hFiberEq, hScaleEq] at hFiberApply
  have hZGraded : ∀ v, LocalModels.IsIntegerStep (E.z v) (R * (fun _ : Fin k => 1) v) := fun v => by simpa using hz v
  have hgr : ∀ i ∈ Finset.range (expansionSize k R), h.normalizedDegreeScore (CellComplex.cellClosure h i (expansionComap h E E.z R)) =
      h.normalizedDegreeScore ((E.eval2 (0, 1)).step (((k * R : ℕ) : ℝ) - ((expansionSize k R - 1 - i : ℕ) : ℝ))) := by
    intro i hi
    rw [cellClosure_rounded_eq_torus h E h₀ E.z R i, torusConjugate_eq_jointVertexSub h E R hz, cellClosure_jointVertexSub_eq_step h E h₀ R hZGraded (Finset.mem_range.1 hi)]
  have hSumReflect := Finset.sum_range_reflect
    (fun j : ℕ => h.normalizedDegreeScore ((E.eval2 (0, 1)).step (((k * R : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) (expansionSize k R)
  try dsimp only at hSumReflect
  rw [Finset.sum_congr rfl hgr, hSumReflect, hFiberApply, Finset.sum_neg_distrib, neg_neg]
  rw [show expansionSize k R = 2 * (k * R) by unfold expansionSize; ring]

theorem tower_error_le (k R : ℕ) (hR : 1 ≤ R) :
    ((expansionSize k R : ℕ) : ℝ) * (Nat.clog 2 (expansionSize k R) : ℝ) * Real.log 2 ≤
      2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [expansionSize]
  have hScaleAux24 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLogTwoLeLogTwiceR : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hlk : 0 ≤ Real.log (2 * k + 1) := Real.log_nonneg (by linarith)
  have hIdCast : ((expansionSize k R : ℕ) : ℝ) = 2 * k * R := by simp [expansionSize]
  have hIdGtOne : 1 < expansionSize k R := by
    unfold expansionSize
    rw [mul_assoc]
    have := Nat.mul_le_mul hk hR
    omega
  have hc : (Nat.clog 2 (expansionSize k R) : ℝ) * Real.log 2 ≤ Real.log (2 * (2 * k * R)) := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hIdGtOne
    have hClogLe : 2 ^ Nat.clog 2 (expansionSize k R) ≤ 2 * expansionSize k R := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (expansionSize k R)) with h0 | h0
      · rw [h0]; omega
      · have he : Nat.clog 2 (expansionSize k R) = (Nat.clog 2 (expansionSize k R)).pred + 1 := (Nat.succ_pred_eq_of_pos h0).symm
        rw [he, pow_succ]
        omega
    have hClogLeReal : (2 : ℝ) ^ Nat.clog 2 (expansionSize k R) ≤ 2 * (2 * k * R) := by
      rw [← hIdCast]; exact_mod_cast hClogLe
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hClogLeReal
  have hLogBound : Real.log (2 * (2 * k * R)) ≤ (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) := by
    have hsplit : Real.log (2 * (2 * (k : ℝ) * R)) = Real.log (2 * k) + Real.log (2 * R) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
    have hLogMono : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * k + 1) := Real.log_le_log (by linarith) (by linarith)
    have hq : Real.log (2 * k + 1) ≤ Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hScaleAux24]
      exact mul_le_mul_of_nonneg_left hLogTwoLeLogTwiceR hlk
    have hex : (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) =
        Real.log (2 * R) + Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by ring
    rw [hsplit, hex]
    linarith
  calc ((expansionSize k R : ℕ) : ℝ) * (Nat.clog 2 (expansionSize k R) : ℝ) * Real.log 2
      = (2 * k * R) * ((Nat.clog 2 (expansionSize k R) : ℝ) * Real.log 2) := by rw [hIdCast]; ring
    _ ≤ (2 * k * R) * ((1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R)) :=
        mul_le_mul_of_nonneg_left (hc.trans hLogBound) (by positivity)
    _ = 2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by ring

end GaloisData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_height_le_neg_score (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.ExpansionData k), E.H ≤ H → E.IsAdapted (0, 1) → ∀ R : ℕ, 1 ≤ R →
    (∀ v, LocalModels.IsIntegerStep (E.z v) R) →
      h.integratedScore (E.eval2 (0, 1)) ≤ -h.normalizedDegreeScore (expansionComap h E E.z R) + C * R * Real.log (2 * R) := by
  refine ⟨2 * k * (1 + Real.log (2 * k + 1) / Real.log 2), ?_, fun E _ h₀ R hR hz => ?_⟩
  · have hScaleAux24 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlk : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hq := div_nonneg hlk hScaleAux24.le
    exact mul_nonneg (by linarith) (by linarith)
  · have hsum := GaloisData.sum_score_cellClosure_eq_neg_height h E h₀ R hz
    have hResult := CellComplex.RangeEstimates.degree_le_sum_cellClosure (GaloisData.generated_roundedGamma h E R hz)
    have hm := GaloisData.tower_error_le k R hR
    rw [hsum] at hResult
    linarith

end ZetaTheory.GridApproximation.Scatter
