/- Reading edition
Builds a finite point with an integer step and height at most a constant times tσ+t+1 that
lies within distance 3 of the t-scaled partition element. The same closeness holds after
every reduction and restriction map.
-/

module
public import P.AuxiliaryBounds.F.FieldRationalNearPartitions
public import P.AuxiliaryBounds.D.DiscreteInterleavedApproximation
public import P.AuxiliaryBounds.F.FieldIntegerStepRescaling
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_integer_step_approx_smul_partition (w : Setup2 L) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : AuxiliaryTheory.PrimeCoordinates.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : w.W.M.F, w.isFiniteBasic y ∧ IsIntegerStep y R₀ ∧ w.negativeDegreeIntegral y ≤ w.supportedSet * (t * σ + t + 1) ∧
      dist y (t.toNNReal • partitionValue w.W Z) ≤ 3 ∧
      (∀ p : Place2 L, dist (w.restrictValue p y) (t.toNNReal • partitionValue (w.A.res p.1.P) Z) ≤ 3) ∧
      ∀ P ∈ w.SubFamily, dist (w.reduce2 P y) (t.toNNReal • partitionValue (w.A.res P) Z) ≤ 3 := by
  have hTPos : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one hTPos]; exact ht
  obtain ⟨y₀, hy₀, hd₀, -⟩ := exists_rat_near_partition w hDataZ hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, hzAux, -, hD, hzSpec⟩ := exists_integer_step_approx_smul_of_rat w hy₀ ht
  have hSigmaDivInv : σ / (1 / t) = σ * t := by field_simp
  rw [hSigmaDivInv] at hzAux
  have hNLeRZero : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have hCoeTToNNReal : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ hTPos.le
  have htMulInv : t * (1 / t) = 1 := by field_simp
  have hDNonneg : (0 : ℝ) ≤ w.supportedSet := le_trans (Nat.cast_nonneg _) w.reduction8.filtrationScore_le_genericInner
  have hScaledDistLeOne : dist (t.toNNReal • y₀) (t.toNNReal • partitionValue w.W Z) ≤ 1 := by
    rw [MetricCone.dist_smul_smul, hCoeTToNNReal]
    calc t * dist y₀ (partitionValue w.W Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ hTPos.le
      _ = 1 := htMulInv
  have hReducedDistLeThree : ∀ p : Place2 L, dist (w.restrictValue p z) (t.toNNReal • partitionValue (w.A.res p.1.P) Z) ≤ 3 := by
    intro p
    have h1 : dist (w.restrictValue p z) (w.restrictValue p (t.toNNReal • y₀)) ≤ 2 :=
      (ZeroEstimates.Field.LocalExpansionData.lipschitz_reduce w.toLocalExpansionData p z (t.toNNReal • y₀)).trans hzSpec
    have hF : w.restrictValue p (partitionValue w.W Z) = partitionValue (w.A.res p.1.P) Z :=
      ZeroEstimates.Field.LocalExpansionData.reduce_filtration_of_adapted w.toLocalExpansionData p _ (partitionPath_isAdapted hDataZ)
    have h2 : dist (w.restrictValue p (t.toNNReal • y₀)) (t.toNNReal • partitionValue (w.A.res p.1.P) Z) ≤ 1 := by
      have hs : w.restrictValue p (t.toNNReal • y₀) = t.toNNReal • w.restrictValue p y₀ := ReductionData6.reduce_smul _ _ _
      rw [hs, ← hF, MetricCone.dist_smul_smul, hCoeTToNNReal]
      calc t * dist (w.restrictValue p y₀) (w.restrictValue p (partitionValue w.W Z)) ≤ t * (1 / t) :=
            mul_le_mul_of_nonneg_left ((ZeroEstimates.Field.LocalExpansionData.lipschitz_reduce w.toLocalExpansionData p _ _).trans hd₀) hTPos.le
        _ = 1 := htMulInv
    calc dist (w.restrictValue p z) (t.toNNReal • partitionValue (w.A.res p.1.P) Z)
          ≤ dist (w.restrictValue p z) (w.restrictValue p (t.toNNReal • y₀)) +
            dist (w.restrictValue p (t.toNNReal • y₀)) (t.toNNReal • partitionValue (w.A.res p.1.P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num
  refine ⟨z, hf, hN.mono hNLeRZero, ?_, ?_, hReducedDistLeThree, fun P hP => ?_⟩
  · calc w.negativeDegreeIntegral z ≤ t * (w.supportedSet * (σ + 1)) := hD
      _ ≤ w.supportedSet * (t * σ + t + 1) := by nlinarith
  · calc dist z (t.toNNReal • partitionValue w.W Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • partitionValue w.W Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add hzSpec hScaledDistLeOne
      _ = 3 := by norm_num
  · rw [Setup2.prime_reduction_eq_reduce_filtration w hP]
    exact hReducedDistLeThree (w.primePoint P hP)

end ZeroEstimates.Field.Quantitative2
