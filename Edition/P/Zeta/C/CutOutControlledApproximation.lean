/- Reading edition
Proves scaling compatibility of the stabilizer projection and cut-out, a sign identity for
Gram pairings, and that the cut-out of a sum is controlled by a square-root bound.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.CutOutApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

private theorem stabilizerProj_smul {Γ : Type} (X : SampleDomain → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    stabilizerProj X (K • z) = K • stabilizerProj X z := by
  have hc := stabilizer_fixed_closed_subcone (X := w.A.M.F) X
  have hp := subcone_projection_estimates hc.1 hc.2 z
  refine EquivariantIndependence.proj_eq_of_gram_bounds hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [inner_smul_left2, inner_smul_left2]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [normOf_smul, inner_smul_smul, show stabilizerProj X z = CompleteCATZeroSpace.proj {y | Invariant2 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

private theorem cutOut_smul_of_fixed {Γ : Type} [Fintype Γ] {X : SampleDomain → Γ} (hX : Uniform2 X) {v : w.A.M.F}
    (hWitness : Invariant2 X v) (K : ℝ≥0) :
    cut2 w.A.toEquivariantModel K (K • v) = K • cut2 w.A.toEquivariantModel 1 v := by
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hSmulFixed6 : Invariant2 X (K • v) := (stabilizer_fixed_closed_subcone X).1.smul K _ hWitness
  rw [signedStep_eq hB hSmulFixed6 K, signedStep_eq hB hWitness 1, one_smul, ← smul_box, stabilizerProj_smul]

private theorem gram_neg_expansion_eq {Γ : Type} [Fintype Γ] {X : SampleDomain → Γ} {B : SignedDigitExpansion} (hB : B.Is X) {u : w.A.M.F}
    (hu : Invariant2 X u) : pairing2 u (B.neg2 w.A.toEquivariantModel) = -pairing2 u (partitionValue w.A.toEquivariantModel X) := by
  have hk := SignedDigitExpansion.cancelsOnSteps_of_on (W := w.A.toEquivariantModel) (DigitPartitions.on_of_fixed hB hu)
  have h := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero (SignedDigitExpansion.of_equiv2 (W := w.A.toEquivariantModel) B) u).1 hk
  rw [SignedDigitExpansion.Is.top hB] at h
  linarith

theorem controlledApprox_cutOut_add {Γ : Type} [Fintype Γ] (u v : StructuralData w Γ) (K : ℝ≥0) {δ₃ errorTerm9 : ℝ}
    (h₃ : TransferCertificate.familyNorm (TransferCertificate.cutOutInWeight 1 v) ≤ δ₃)
    (h₄ : ∀ X : SampleDomain → Γ, Uniform2 X → pairing2 (u.Y X) (partitionValue w.A.toEquivariantModel X) - errorTerm9 ≤ pairing2 (u.Y X) (v.Y X)) :
    TransferCertificate.ControlledApprox (TransferCertificate.cutOutInWeight K (TransferCertificate.add (v.smul K) u)) u
      (√(2 * K * errorTerm9 + 2 * K * δ₃ * TransferCertificate.familyNorm u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  intro X hX
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hu : Invariant2 X (u.Y X) := u.fix X hX
  have hWitness : Invariant2 X (v.Y X) := v.fix X hX
  have hSmulFixed6 : Invariant2 X (K • v.Y X) := (stabilizer_fixed_closed_subcone X).1.smul K _ hWitness
  have hy : Invariant2 X (K • v.Y X ⊞₂ u.Y X) := (stabilizer_fixed_closed_subcone X).1.box _ hSmulFixed6 _ hu
  show dist (cut2 w.A.toEquivariantModel K (K • v.Y X ⊞₂ u.Y X)) (u.Y X) ≤ _
  set c := cut2 w.A.toEquivariantModel K (K • v.Y X ⊞₂ u.Y X)
  have hUnselected : TransferCertificate.familyNorm u = norm2 (u.Y X) := TransferCertificate.unselectedFactor_eq_normFromZero u X hX
  have hn1 : TransferCertificate.familyNorm (TransferCertificate.cutOutInWeight 1 v) = norm2 (cut2 w.A.toEquivariantModel 1 (v.Y X)) :=
    TransferCertificate.unselectedFactor_eq_normFromZero (TransferCertificate.cutOutInWeight 1 v) X hX
  have hd : dist c (cut2 w.A.toEquivariantModel K (K • v.Y X)) ≤ norm2 (u.Y X) := by
    refine (dist_weight_cut_le (hy.fixed_by_finite_coord_stabilizer hX.1) (hSmulFixed6.fixed_by_finite_coord_stabilizer hX.1) K).trans (le_of_eq ?_)
    rw [dist_comm, dist_self_box]
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hCutNorm : norm2 (cut2 w.A.toEquivariantModel K (K • v.Y X)) ≤ K * δ₃ := by
    rw [cutOut_smul_of_fixed hX hWitness K, normOf_smul]
    exact mul_le_mul_of_nonneg_left (hn1 ▸ h₃) hK0
  have hnc : norm2 c ≤ norm2 (u.Y X) + K * δ₃ := by
    have e : ∀ x : w.A.M.F, norm2 x = dist 0 x := fun x => by
      rw [← dist_self_box (0 : w.A.M.F) x, zero_box]
    rw [e, e] at *
    have := dist_triangle (0 : w.A.M.F) (cut2 w.A.toEquivariantModel K (K • v.Y X)) c
    rw [dist_comm (cut2 w.A.toEquivariantModel K (K • v.Y X)) c] at this
    linarith
  have hip : norm2 (u.Y X) ^ 2 - K * errorTerm9 ≤ pairing2 c (u.Y X) := by
    have h1 := (subcone_projection_estimates (stabilizer_fixed_closed_subcone (X := w.A.M.F) X).1 (stabilizer_fixed_closed_subcone X).2
      (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.neg2 w.A.toEquivariantModel)).2.2.1 _ hu
    have hce : c = stabilizerProj X (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.neg2 w.A.toEquivariantModel) := signedStep_eq hB hy K
    rw [hce]
    refine le_trans ?_ h1
    rw [inner_comm]
    have h2 := inner_box_left_of_compatible (u.Y X) (K • v.Y X ⊞₂ u.Y X) (K • B.neg2 w.A.toEquivariantModel)
    have h3 := inner_box_left_of_compatible (u.Y X) (K • v.Y X) (u.Y X)
    rw [inner_smul_right2] at h2 h3
    rw [inner_self] at h3
    rw [gram_neg_expansion_eq hB hu] at h2
    have h5 := h₄ X hX
    nlinarith [mul_le_mul_of_nonneg_left h5 hK0]
  have hCNonneg : 0 ≤ norm2 c := normOf_nonneg c
  have hsq : norm2 c ^ 2 ≤ (norm2 (u.Y X) + K * δ₃) ^ 2 := pow_le_pow_left₀ hCNonneg hnc 2
  have hds := dist_sq_eq_norm_sq_sub_inner c (u.Y X)
  have hDistSq : dist c (u.Y X) ^ 2 ≤
      2 * K * errorTerm9 + 2 * K * δ₃ * TransferCertificate.familyNorm u + (K : ℝ) ^ 2 * δ₃ ^ 2 := by
    rw [hds, hUnselected]
    nlinarith
  exact Real.le_sqrt_of_sq_le hDistSq

end ZetaTheory.Filter.CutOutApprox
