/- Reading edition
Under an entropy bound, constructs a finite basic integer-step element with controlled
degree and squared norm within distance 3 of the scaled partition, globally and at every
prime.
-/

module

public import P.AuxiliaryBounds.S.ShearGramLowerBoundBudget
public import P.AuxiliaryBounds.I.IntegerPointNearPartition
public import P.AuxiliaryBounds.U.UniformCoordinateToolkit
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels AuxiliaryTheory.PrimeCoordinates.Locality

theorem exists_scaled_grid_approx (w : Setup2) {T scale12 lo : ℝ} (hT : 100 ≤ T) (hScaleLarge : 100 ≤ scale12) (hlo : 1 ≤ lo)
    (hLoLe4 : lo ≤ scale12) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) (hH : H Z ≤ 4 * T) :
    ∃ x' : w.A.M.F, w.A.isFiniteBasic x' ∧ IsIntegerStep x' (shearGridSize scale12 T) ∧ w.d.D x' ≤ 2000 * (lo * T + lo + 1) ∧
      dist x' (lo.toNNReal • partitionValue w.A.toEquivariantModel Z) ≤ 3 ∧
      (∀ P : Nat.Primes, dist (w.A.restrictValue P x') (lo.toNNReal • partitionValue (w.A.res P) Z) ≤ 3) ∧
      norm2 x' ^ 2 ≤ 10 * scale12 ^ 2 * T := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hHZLeTSq : H Z ≤ T ^ 2 := by nlinarith
  have hLogTLeT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogLoLeScale : Real.log lo ≤ scale12 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogTLoBound : Real.log (T * lo) ≤ T + scale12 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : lo * 20 * T * (1 + Real.log (T * lo)) + 3 ≤ (shearGridSize scale12 T : ℝ) := by
    have h1 : lo * 20 * T * (1 + Real.log (T * lo)) ≤ scale12 * 20 * T * (1 + T + scale12) := by
      have hOneAddLogTLoNonneg : 0 ≤ 1 + Real.log (T * lo) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * lo); linarith
      calc lo * 20 * T * (1 + Real.log (T * lo)) ≤ scale12 * 20 * T * (1 + Real.log (T * lo)) := by
            apply mul_le_mul_of_nonneg_right _ hOneAddLogTLoNonneg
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
  obtain ⟨y, hf, hint, hD, hd, hP⟩ := exists_integer_point_near_scaled_partition w.additionLawsExistIff hDataZ hOneLeT hHZLeTSq hlo hR₀
  refine ⟨y, hf, hint, hD, hd, hP, ?_⟩
  have hPartitionNormSqEqHZ : norm2 (partitionValue w.A.toEquivariantModel Z) ^ 2 = H Z := normFromZero_partitionElement_sq hDataZ
  have hPartitionNormLeTwoSqrtT : norm2 (partitionValue w.A.toEquivariantModel Z) ≤ 2 * √T := by
    have h0 : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel Z) := dist_nonneg
    have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg T]
  have hny : norm2 y ≤ 3 + lo * (2 * √T) := by
    have h1 : norm2 y ≤ dist y (lo.toNNReal • partitionValue w.A.toEquivariantModel Z) + norm2 (lo.toNNReal • partitionValue w.A.toEquivariantModel Z) :=
      dist_triangle _ _ _
    rw [MetricCone.normOf_smul, Real.coe_toNNReal _ (by linarith)] at h1
    have : lo * norm2 (partitionValue w.A.toEquivariantModel Z) ≤ lo * (2 * √T) := mul_le_mul_of_nonneg_left hPartitionNormLeTwoSqrtT (by linarith)
    linarith
  have hy0 : 0 ≤ norm2 y := dist_nonneg
  have hSqrtTSq : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hb : lo * (2 * √T) ≤ scale12 * (2 * √T) := mul_le_mul_of_nonneg_right hLoLe4 (by positivity)
  have hsq : (3 + scale12 * (2 * √T)) ^ 2 ≤ 10 * scale12 ^ 2 * T := by
    nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - scale12 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
  nlinarith

end ZeroEstimates
