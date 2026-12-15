/- Reading edition
Constructs a finite basic integer-step element of bounded height and squared norm lying
within distance 3 of the scaled partition of a nondegenerate variable, globally and at
each prime.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
public import P.AuxiliaryBounds.S.ScaledPartitionLatticePoint
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.InfinityChartExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_infinity_chart_approx (w : Setup2 L) {T scale12 t : ℝ} (hT : 100 ≤ T) (hScaleLarge : 100 ≤ scale12) (hHeightLeT : w.supportedSet ≤ T)
    (hOneLe41 : 1 ≤ t) (ht : t ≤ scale12) {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (hDataZ : Uniform2 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.isFiniteBasic y ∧ IsIntegerStep y (shearGridSize scale12 T) ∧ w.negativeDegreeIntegral y ≤ scale12 ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • partitionValue w.W Z) ≤ 3 ∧
      (∀ P ∈ w.SubFamily, dist (w.reduce2 P y) (t.toNNReal • partitionValue (w.A.res P) Z) ≤ 3) ∧
      norm2 y ^ 2 ≤ 10 * scale12 ^ 2 * T := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hLocZ : Loc Z := hDataZ.1
  have hHZLeTwoT : AuxiliaryTheory.PrimeCoordinates.H Z ≤ 2 * T := by
    rw [Uniform2.H hDataZ]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have hHZLeTSq : AuxiliaryTheory.PrimeCoordinates.H Z ≤ T ^ 2 := by nlinarith
  have hLogTLeT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hTPos).trans (by linarith)
  have hLogSmallTLeScale : Real.log t ≤ scale12 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogProductLeTAddScale : Real.log (T * t) ≤ T + scale12 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (shearGridSize scale12 T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ scale12 * 20 * T * (1 + T + scale12) := by
      have hOneAddLogProductNonneg : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ scale12 * 20 * T * (1 + Real.log (T * t)) := by
            apply mul_le_mul_of_nonneg_right _ hOneAddLogProductNonneg
            nlinarith
        _ ≤ scale12 * 20 * T * (1 + T + scale12) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : scale12 * 20 * T * (1 + T + scale12) + 3 ≤ scale12 ^ 2 * T ^ 2 := by
      have a1 : 20 * scale12 * T ^ 2 ≤ scale12 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hScaleLarge (by positivity : (0:ℝ) ≤ scale12 * T ^ 2)
        nlinarith [this]
      have a2 : 20 * scale12 ^ 2 * T ≤ scale12 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ scale12 ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * scale12 * T + 3 ≤ scale12 ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ scale12 * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ scale12 * T)
        nlinarith [this]
      nlinarith
    have h3 : scale12 ^ 2 * T ^ 2 ≤ (shearGridSize scale12 T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := exists_integer_step_approx_smul_partition w hLocZ hOneLeT hHZLeTSq hOneLe41 hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.supportedSet * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right hHeightLeT hX
    have e2 : T * (t * T + t + 1) ≤ scale12 ^ 2 * T ^ 2 := by
      have hSmallTMulTLeScaleMulT : t * T ≤ scale12 * T := mul_le_mul_of_nonneg_right ht hTPos.le
      have hScaleSumLeScaleSqMulT : scale12 * T + scale12 + 1 ≤ scale12 ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have hPartitionNormSqEqH : norm2 (partitionValue w.W Z) ^ 2 = AuxiliaryTheory.PrimeCoordinates.H Z := normFromZero_partitionElement_sq hLocZ
    have hPartitionNormLeTwoSqrtT : norm2 (partitionValue w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ norm2 (partitionValue w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : norm2 y ≤ 3 + t * (2 * √T) := by
      have h1 : norm2 y ≤ dist y (t.toNNReal • partitionValue w.W Z) + norm2 (t.toNNReal • partitionValue w.W Z) :=
        dist_triangle _ _ _
      rw [MetricCone.normOf_smul, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * norm2 (partitionValue w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left hPartitionNormLeTwoSqrtT (by linarith)
      linarith
    have hy0 : 0 ≤ norm2 y := dist_nonneg
    have hSqrtTSqEqT : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ scale12 * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + scale12 * (2 * √T)) ^ 2 ≤ 10 * scale12 ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - scale12 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end ZeroEstimates.Field.Quantitative2.InfinityChartExtension
