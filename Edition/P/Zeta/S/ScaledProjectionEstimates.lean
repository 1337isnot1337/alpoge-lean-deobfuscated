/- Reading edition
For a bounded nonnegative scalar and a nondegenerate family, the scaled projection has
vanishing measured volume and distance to the base point at most a quadratic bound.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SingleSpike
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_proj_volume_zero_dist_le : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q : ℕ) [NeZero q] (t : ℝ) (X : SampleDomain → ResidueVector E.w.D q), 1 ≤ m → (r : ℝ) ≤ E.Z → 0 ≤ t →
      t ≤ E.g.β * E.Z → E.IsAdmissibleModulus3 m r q → Uniform2 X →
      E.S.volume3 (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X))) = 0 ∧
        dist (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X))) ImportedChain.o ≤ E.A * E.Z ^ 2 := by
  refine ⟨0, fun E _ m r q _ t X _ hr ht hQCond _ hX => ⟨(E.S.stageFactor.center_properties _ 0).2.1, ?_⟩⟩
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hloc : Loc (E.upper_companion r X) := hX.1.of_determined fun ω ω' h => by
    simp only [ZeroDensityData2.upper_companion, Quantitative2.Setup2.galoisIntegerLift, h]
  have hH : H (E.upper_companion r X) ≤ Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ r))) :=
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.entropy_le_log_card2 hloc
  have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
  have hcard : (Fintype.card (ResidueVector E.w.D (E.P ^ r)) : ℝ) = ((E.P : ℝ) ^ Fintype.card E.w.D) ^ r := by
    rw [show Fintype.card (ResidueVector E.w.D (E.P ^ r)) = (E.P ^ r) ^ Fintype.card E.w.D by
      simp [ResidueVector, Fintype.card_fun, ZMod.card]]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hLogPPowCardLeLogZ : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
    Real.log_le_log (pow_pos hP _) E.pow_le
  have hLogZNonneg : 0 ≤ Real.log E.Z := Real.log_nonneg hOneLeZ
  have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLogCardLeZSq : Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ r))) ≤ E.Z ^ 2 := by
    rw [hcard, Real.log_pow]
    calc (r : ℝ) * Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ E.Z * Real.log E.Z :=
          mul_le_mul hr hLogPPowCardLeLogZ (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast E.p.1.P.prop.one_lt.le)))
            (by linarith)
      _ ≤ E.Z * E.Z := mul_le_mul_of_nonneg_left hLogZLe (by linarith)
      _ = E.Z ^ 2 := by ring
  have h1 : norm2 (partitionValue E.w.W (E.upper_companion r X)) ^ 2 ≤ E.Z ^ 2 := by
    rw [normFromZero_partitionElement_sq hloc]
    exact hH.trans hLogCardLeZSq
  have h0 := normOf_nonneg (partitionValue E.w.W (E.upper_companion r X))
  have hn : norm2 (partitionValue E.w.W (E.upper_companion r X)) ≤ E.Z := by nlinarith
  have hc' : norm2 (partitionValue E.w.W (E.upper_companion r X)).center2 ≤ norm2 (partitionValue E.w.W (E.upper_companion r X)) := by
    have h2 := Filtration2.normOf_truncation_sq (by rw [FiniteRankModel.lattice_unitDim_eq]; exact E.w.W.mass) (partitionValue E.w.W (E.upper_companion r X))
    have h3 := normOf_nonneg (partitionValue E.w.W (E.upper_companion r X)).center2
    nlinarith [sq_nonneg (partitionValue E.w.W (E.upper_companion r X)).mean2]
  have htA : t ≤ (E.A : ℝ) := by
    simp only [ZeroDensityData2.A, Real.coe_toNNReal']
    exact hQCond.trans (le_max_left _ _)
  calc dist (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X))) ImportedChain.o
        = norm2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X)).center2 := E.S.stageFactor.dist_center_origin _
    _ = t * norm2 (partitionValue E.w.W (E.upper_companion r X)).center2 := by rw [Filtration2.truncation_smul, normOf_smul, Real.coe_toNNReal _ ht]
    _ ≤ t * E.Z ^ 2 := mul_le_mul_of_nonneg_left (hc'.trans (hn.trans (by nlinarith))) ht
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_right htA (by positivity)

end ZetaTheory.ZeroDensityData2.SingleSpike

end
