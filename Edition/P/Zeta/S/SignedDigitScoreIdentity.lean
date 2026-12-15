/- Reading edition
Computes the score of the signed digit subspace for integer step profiles as the negative
sum of the heights of the component filtrations.
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.ZeroEstimates.I.IntegerStepGenericFiberAndHeight

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem score_signedDigit_eq_neg_height {k : ℕ} (z : Fin k → h.W.M.F) (hz : ∀ v, h.isFiniteBasic (z v)) (R : ℕ) (hR : ∀ v, LocalModels.IsIntegerStep (z v) R) :
    h.normalizedDegreeScore (stepTensor2 h z R) = -∑ v, h.integratedScore (z v) := by
  have hw : ∀ p : Fin k × Fin (2 * R), h.W.Generated ((z p.1).step ((R : ℝ) - ((p.2 : ℕ) : ℝ))) :=
    fun p => (hz p.1).2 _
  rw [stepTensor2, h.toExt.score_sigmaTensor_eq_sum _ hw, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [CellComplex.height_eq_neg_sum_scores (hz v) (hR v), neg_neg]
  rw [Fin.sum_univ_eq_sum_range (fun i => h.normalizedDegreeScore ((z v).step ((R : ℝ) - (i : ℝ)))) (2 * R)]
  symm
  refine Finset.sum_nbij' (fun j : ℤ => ((R : ℤ) - j).toNat) (fun i : ℕ => (R : ℤ) - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ioc]
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    have e : ((((R : ℤ) - j).toNat : ℕ) : ℝ) = (R : ℝ) - (j : ℝ) := by
      rw [show ((((R : ℤ) - j).toNat : ℕ) : ℝ) = ((((R : ℤ) - j).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    simp only [e, sub_sub_cancel]

end ZetaTheory.GridApproximation.Scatter
