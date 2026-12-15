/- Reading edition
Bounds the change in a finite-place Busemann value by Aγ when a disjointly supported
filtration is added before scaling, provided the combined error fits that bound.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Zeta.P.PerturbedRayAdditionEstimate
public import P.Zeta.R.RenamingInvarianceAndSupportTransfer

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace LocalApproximationData

theorem drop (U : LocalApproximationData h p ℓ A ρ o) {γ : ℝ}
    (hγ : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
      A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o → ∀ z w : h.W.M.F, Small2 h.toExt ρ z →
      Small2 h.toExt ρ w → IsSeparatedSupport h.toExt {u} {z, w} →
        |U.s.toReductionData7.b z (U.s.toReductionData7.nu2 (A • (u ⊞₂ w))) - U.s.toReductionData7.b z (U.s.toReductionData7.nu2 (A • w))| ≤ A * γ := by
  intro y u hU z w hz hw hap
  obtain ⟨i, u₁, z₁, w₁, J, hBound, hzJ, hWeighted, hu₁, hz₁, hw₁, hnz, hNormEq, hdu, hUnit, heq⟩ :=
    RayAdditionTransfer.exists_move_weighted_copies U hU hz hw hap
  obtain ⟨z₂, hTruncZ, hzRep, hzSteps, hTruncZEstimate⟩ := exists_truncate_rep_stepsIn h.toExt hz₁ hzJ U.hThetaPos2
  obtain ⟨w₂, hwTruncate, hwRep, hwSteps, hTruncWEstimate⟩ := exists_truncate_rep_stepsIn h.toExt hw₁ hWeighted U.hThetaPos2
  have hρ : 0 ≤ ρ := (MetricCone.normOf_nonneg _).trans hnz
  have hθ : 0 ≤ U.θ := U.hThetaPos2.le
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast U.one_le_A
  have hThetaBound := U.radius_le
  have hmono : ρ + U.θ ≤ A * (ρ + U.θ) := le_mul_of_one_le_left (by linarith) hA
  have hNormZLe : norm2 z₂ ≤ ρ + U.θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at hTruncZEstimate
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + U.θ
    linarith
  have hwRadius : norm2 w₂ ≤ ρ + U.θ := by
    have := dist_triangle w₂ w₁ 0
    rw [dist_comm] at hTruncWEstimate
    change dist w₁ 0 ≤ ρ at hNormEq
    change dist w₂ 0 ≤ ρ + U.θ
    linarith
  have hzTwoMem : z₂ ∈ admissibleLocalDirections h.toExt U.r' := ⟨hTruncZ, hzRep, by linarith, J, hBound, hzSteps⟩
  have hSmulWMem : A • w₂ ∈ admissibleLocalDirections h.toExt U.r' := by
    obtain ⟨a, ha⟩ := hwRep
    refine ⟨BusemannSystem.isCentered_smul hwTruncate A, ⟨A * a, ha.smul A⟩, ?_, J, hBound, RayAdditionTransfer.supported_on_smul2 A hwSteps⟩
    rw [MetricCone.normOf_smul]
    exact (mul_le_mul_of_nonneg_left hwRadius A.2).trans hThetaBound
  have hFormImage : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (U.pointPairs i).2) := by
    obtain ⟨hScaledImage, -⟩ := U.covers3
    have h0 : HasZeroFirstMoment (A • (permutingSymmetry h.toExt).φ (U.pointPairs i).2) := (hScaledImage _ (U.mem i).2.1).1
    unfold HasZeroFirstMoment at h0 ⊢
    rw [Filtration2.degree_smul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ne_of_gt (show (0 : ℝ) < A by linarith))
  have key := RayAdditionTransfer.drop_of_close_inputs (IntegralModelData.rayGeometry (h.matrixBlock p)) U.s.point_to_model_spec U.bounded_images_form_sublattice U.covers3 U.adm
    (U.mem i).2.1 hFormImage hu₁ hz₁ hw₁ hzTwoMem hwTruncate hSmulWMem hdu hTruncZEstimate hTruncWEstimate hUnit hnz hNormEq U.power_bound U.kappa_nonneg2
  rw [heq]
  have hThetaProductLe : A * U.θ * (6 * ρ + 4 * U.θ) ≤ A * U.θ * (10 * ρ + 5 * U.θ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A.2 hθ)
  linarith

end LocalApproximationData

end ZetaTheory.ScalarExtensionEquiv
