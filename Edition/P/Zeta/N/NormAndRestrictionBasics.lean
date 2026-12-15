/- Reading edition
Shows that the distance to zero equals the norm in the cone metric space. Also shows that
restricting a family to smaller moduli preserves any uniform norm bound on nondegenerate
inputs.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PartitionElementBracketCalculus
public import P.Zeta.I.IndependentSumGram
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.WideExpansionSupport

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dist_zero_eq_norm2 (x : w.A.M.F) : dist x 0 = norm2 x := by
  have h := MetricCone.dist_sq_eq_norm_sq_sub_inner x (0 : w.A.M.F)
  rw [normOf_eq_zero.2 rfl, inner_zero_right2] at h
  have h' : dist x 0 ^ 2 = norm2 x ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg (normOf_nonneg _) two_ne_zero).1 h'

theorem norm_restrict_le {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (y : StructuralData w (∀ α, ZMod (q α))) {M : ℝ} (hy : ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → norm2 (y.Y X) ≤ M)
    {X : SampleDomain → ∀ α, ZMod (q' α)} (hX : Uniform2 X) : norm2 ((restrict2 1 q' y).Y X) ≤ M := by
  obtain ⟨A, hA, hIndepAX⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) hX.1
  have hPairXANondegenerate : Uniform2 (pair2 X A) := nondegenerate_pair_iff.2 ⟨hX, hA, hIndepAX.symm⟩
  have hPairAXNondegenerate : Uniform2 (pair2 A X) := nondegenerate_pair_iff.2 ⟨hA, hX, hIndepAX⟩
  have hPairNondeg : Uniform2 (pair2 (fun o => liftAdd (A o) (X o)) X) :=
    Uniform2.shearMatrix hPairAXNondegenerate (fun d => Equiv.addRight (fun α => ((d α).val : ZMod (q α))))
  have hB : Uniform2 (fun o => liftAdd (A o) (X o)) := (nondegenerate_pair_iff.1 hPairNondeg).1
  have hProjZero : stabilizerProj X ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A) = 0 :=
    ZetaTheory.SelectedCoordinatePairs.proj_add_smul_partition w.A.toEquivariantModel hX.1 hA.1 hIndepAX.symm (polar_of_firstMoment_eq_zero (A := w.A) zero_firstMoment) (IndependentSums.fixedByStabilizer_zero X) 1
  have hYEq : (restrict2 1 q' y).Y X =
      stabilizerProj X (y.Y (fun o => liftAdd (A o) (X o)) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A) := by
    show (push (swapLiftModulusFamily 1 q' y)).Y X = _
    rw [push_apply_of_nondegenerate_pair _ X A hPairXANondegenerate]
    rfl
  have hDistLe : dist (y.Y (fun o => liftAdd (A o) (X o)) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A)
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A) ≤ dist (y.Y (fun o => liftAdd (A o) (X o))) 0 := by
    have h := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible (y.Y (fun o => liftAdd (A o) (X o))) ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A)
      (0 : w.A.M.F) ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A)
    rwa [dist_self, add_zero] at h
  have hd : dist ((restrict2 1 q' y).Y X) 0 ≤ norm2 (y.Y (fun o => liftAdd (A o) (X o))) := by
    rw [hYEq, ← hProjZero]
    refine (ForwardStep.dist_stabilizerProj_le X _ _).trans (hDistLe.trans (le_of_eq ?_))
    exact dist_zero_eq_norm2 _
  rw [← dist_zero_eq_norm2]
  exact hd.trans (hy _ hB)

end ZetaTheory.PrimePowerApproximation.WideExpansionSupport
