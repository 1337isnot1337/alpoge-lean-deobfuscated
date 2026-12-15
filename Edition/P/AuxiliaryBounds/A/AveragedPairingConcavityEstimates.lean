/- Reading edition
Proves approximate midpoint concavity of the group-averaged shifted pairing for nearly
fixed points, a half-index shift inequality, and a comparison of the averaged pairing with
a local pairing via stabilizer projections.
-/

module
public import P.AuxiliaryBounds.G.GroupAveragedLocalPairings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]
variable {I₀ : Finset CoordSlot} {G : Subgroup RenamingGroup} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : FrobeniusProjectiveFiltration p W.M}

theorem shiftedAveragedPairing_midpoint_le (hG : ∀ g ∈ G, rename2 g (restrictTo I₀) = restrictTo I₀) {η : ℝ} {u u' : W.M.F} (hu : nearFixed I₀ η u)
    (hu' : nearFixed I₀ η u') (θ : ℝ≥0) :
    (shiftedAveragedPairing I₀ G s t w θ u + shiftedAveragedPairing I₀ G s t w θ u') / 2 ≤
      shiftedAveragedPairing I₀ G s t w θ (mid u u') + 2 * η * (t * norm2 w) := by
  have hfix : ∀ x : W.M.F, Invariant2 (restrictTo I₀) (stabilizerProj (restrictTo I₀) x) := fun x =>
    (subcone_projection_estimates (stabilizer_fixed_closed_subcone (restrictTo I₀)).1 (stabilizer_fixed_closed_subcone (restrictTo I₀)).2 x).1
  set v := stabilizerProj (restrictTo I₀) u with hvDef
  set v' := stabilizerProj (restrictTo I₀) u' with hVPrimeDef
  have hWitness : Invariant2 (restrictTo I₀) v := hfix u
  have hv' : Invariant2 (restrictTo I₀) v' := hfix u'
  have hm : Invariant2 (restrictTo I₀) (mid v v') :=
    (IsBoxCone.closed_convex_nonempty (stabilizer_fixed_closed_subcone (restrictTo I₀)).1 (stabilizer_fixed_closed_subcone (restrictTo I₀)).2).convex v hWitness v' hv' (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hmid : mid v v' ⊞₂ θ • indexElement W I₀ = mid (v ⊞₂ θ • indexElement W I₀) (v' ⊞₂ θ • indexElement W I₀) := by
    have := mid_add_rotated_index (W := W) (hG 1 G.one_mem) hWitness hv' θ
    simpa only [one_smul] using this
  have hc := averagedPairing_geodesicConcave (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • indexElement W I₀)
    (v' ⊞₂ θ • indexElement W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (shiftedAveragedPairing I₀ G s t w θ v + shiftedAveragedPairing I₀ G s t w θ v') / 2 ≤
      shiftedAveragedPairing I₀ G s t w θ (mid v v') := by
    rw [shiftedAveraged_eq_of_fixed hG hWitness θ, shiftedAveraged_eq_of_fixed hG hv' θ, shiftedAveraged_eq_of_fixed hG hm θ, hmid]
    have e : mid (v ⊞₂ θ • indexElement W I₀) (v' ⊞₂ θ • indexElement W I₀) =
        interp (v ⊞₂ θ • indexElement W I₀) (v' ⊞₂ θ • indexElement W I₀) (1 / 2) := rfl
    rw [e]
    linarith
  have h1 := shiftedAveragedPairing_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u v
  have h2 := shiftedAveragedPairing_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u' v'
  have h4 := shiftedAveragedPairing_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ (mid v v') (mid u u')
  have h5 : dist (mid v v') (mid u u') ≤ (dist u v + dist u' v') / 2 := by
    rw [MetricCone.mid_eq_half_smul_box, MetricCone.mid_eq_half_smul_box, MetricCone.dist_smul_smul]
    have hb := MetricCone.dist_box_eq_of_compatible v v' u u'
    rw [dist_comm v u, dist_comm v' u'] at hb
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hL : 0 ≤ (t : ℝ) * norm2 w := mul_nonneg t.2 (normOf_nonneg w)
  have hη : 0 ≤ η := le_trans dist_nonneg hu
  have k1_2 := mul_le_mul_of_nonneg_left (show dist u v ≤ η from hu) hL
  have k2 := mul_le_mul_of_nonneg_left (show dist u' v' ≤ η from hu') hL
  have hu0 : dist u v ≤ η := hu
  have hDistPrimesLeEta : dist u' v' ≤ η := hu'
  have hLower8 : (t : ℝ) * norm2 w * dist (mid v v') (mid u u') ≤ (t : ℝ) * norm2 w * η := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  nlinarith

theorem shiftedAveragedPairing_half_shift_le (hG : ∀ g ∈ G, rename2 g (restrictTo I₀) = restrictTo I₀) {η : ℝ} {u : W.M.F} (hu : nearFixed I₀ η u)
    (e : ℝ≥0) :
    shiftedAveragedPairing I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) ≤
      shiftedAveragedPairing I₀ G s t w e u + 2 * η * (t * norm2 w) := by
  have hfix : ∀ x : W.M.F, Invariant2 (restrictTo I₀) (stabilizerProj (restrictTo I₀) x) := fun x =>
    (subcone_projection_estimates (stabilizer_fixed_closed_subcone (restrictTo I₀)).1 (stabilizer_fixed_closed_subcone (restrictTo I₀)).2 x).1
  set v := stabilizerProj (restrictTo I₀) u with hvDef
  have hWitness : Invariant2 (restrictTo I₀) v := hfix u
  have e1 : shiftedAveragedPairing I₀ G s t w (1 / 2 + e) (v ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) =
      shiftedAveragedPairing I₀ G s t w e v := by
    unfold shiftedAveragedPairing
    refine Finset.expect_congr rfl fun g _ => ?_
    rw [half_partition_absorb (hG g g.2) hWitness e]
  have h1 := shiftedAveragedPairing_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) (1 / 2 + e)
    (u ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀))
  have h2 := shiftedAveragedPairing_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e v u
  have hd : dist (u ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) ≤ dist u v := by
    have := MetricCone.dist_box_eq_of_compatible u ((1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) v ((1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀))
    simpa using this
  have hL : 0 ≤ (t : ℝ) * norm2 w := mul_nonneg t.2 (normOf_nonneg w)
  have k1_2 := mul_le_mul_of_nonneg_left (le_trans hd hu) hL
  have k2 := mul_le_mul_of_nonneg_left (show dist v u ≤ η by rw [dist_comm]; exact hu) hL
  rw [e1] at h1
  nlinarith

theorem shiftedAveragedPairing_le_localPairing (hG : ∀ g ∈ G, rename2 g (restrictTo I₀) = restrictTo I₀) {η : ℝ} {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u)
    (hη : nearFixed I₀ η u) (e : ℝ≥0) (hx : nearFixed I₀ η (AuxiliaryTheory.PrimeCoordinates.cut2 W e u))
    (hpr : dist (Lift.subgroupProj G (stabilizerProj (restrictTo I₀) u ⊞₂ e • indexElement W I₀)) (stabilizerProj (restrictTo I₀) (stabilizerProj (restrictTo I₀) u ⊞₂ e • indexElement W I₀)) ≤ η) :
    shiftedAveragedPairing I₀ G s t w e u ≤ ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t • AuxiliaryTheory.PrimeCoordinates.cut2 W e u) w + 5 * η * (t * norm2 w) := by
  have hfix : ∀ x : W.M.F, Invariant2 (restrictTo I₀) (stabilizerProj (restrictTo I₀) x) := fun x =>
    (subcone_projection_estimates (stabilizer_fixed_closed_subcone (restrictTo I₀)).1 (stabilizer_fixed_closed_subcone (restrictTo I₀)).2 x).1
  set v := stabilizerProj (restrictTo I₀) u with hvDef
  have hWitness : Invariant2 (restrictTo I₀) v := hfix u
  have hB : (SignedDigitExpansion.copySupport I₀).Is (restrictTo I₀) := Locality.copySupport_is_iff_ker_eq_agreeOn.2 (ker_restrict I₀)
  have hCutOutEq : AuxiliaryTheory.PrimeCoordinates.cut2 W e v = stabilizerProj (restrictTo I₀) (v ⊞₂ e • indexElement W I₀) := by
    rw [signedStep_eq hB hWitness e]
    simp [SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport]
  have hcf : Invariant2 (restrictTo I₀) (AuxiliaryTheory.PrimeCoordinates.cut2 W e v) := weight_cut_preserves_fixed (Locality.loc_restrict I₀) hWitness e
  have h5 : groupAveragedPairing G s t w (stabilizerProj (restrictTo I₀) (v ⊞₂ e • indexElement W I₀)) =
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t • AuxiliaryTheory.PrimeCoordinates.cut2 W e v) w := by
    rw [← hCutOutEq]
    unfold groupAveragedPairing
    have hg : ∀ g : G, (g : RenamingGroup) • AuxiliaryTheory.PrimeCoordinates.cut2 W e v = AuxiliaryTheory.PrimeCoordinates.cut2 W e v :=
      fun g => hcf g (hG g g.2)
    simp only [hg]
    exact Finset.expect_const ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩ _
  have h1 := shiftedAveragedPairing_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v
  have h2 := shiftedAveraged_eq_of_fixed (s := s) (t := t) (w := w) hG hWitness e
  have h3 := averagedPairing_le_proj (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • indexElement W I₀)
  have h4 := averagedPairing_sub_le_dist (G := G) (s := s) (t := t) (w := w) (Lift.subgroupProj G (v ⊞₂ e • indexElement W I₀))
    (stabilizerProj (restrictTo I₀) (v ⊞₂ e • indexElement W I₀))
  have hScaledCutOutEstimate := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (ξ := w) (s := embed2 (K := PrimeFieldClosure p) p s) (z := t • AuxiliaryTheory.PrimeCoordinates.cut2 W e v)
    (z' := t • AuxiliaryTheory.PrimeCoordinates.cut2 W e u)
  rw [MetricCone.dist_smul_smul] at hScaledCutOutEstimate
  have hCutOutDistLe : dist (AuxiliaryTheory.PrimeCoordinates.cut2 W e v) (AuxiliaryTheory.PrimeCoordinates.cut2 W e u) ≤ dist v u :=
    dist_weight_cut_le (Invariant2.fixed_by_finite_coord_stabilizer hWitness (Locality.loc_restrict I₀)) hu e
  have hL : 0 ≤ (t : ℝ) * norm2 w := mul_nonneg t.2 (normOf_nonneg w)
  have huv : dist u v ≤ η := hη
  have hEtaNonneg : 0 ≤ η := le_trans dist_nonneg huv
  have hvu : dist v u ≤ η := by rw [dist_comm]; exact huv
  have k1_2 := mul_le_mul_of_nonneg_left huv hL
  have k2 := mul_le_mul_of_nonneg_left hpr hL
  have hLower8 : (t : ℝ) * dist (AuxiliaryTheory.PrimeCoordinates.cut2 W e v) (AuxiliaryTheory.PrimeCoordinates.cut2 W e u) * norm2 w ≤
      (t : ℝ) * norm2 w * η := by
    have := mul_le_mul_of_nonneg_left (le_trans hCutOutDistLe hvu) hL
    nlinarith [normOf_nonneg w, t.2, dist_nonneg (x := AuxiliaryTheory.PrimeCoordinates.cut2 W e v) (y := AuxiliaryTheory.PrimeCoordinates.cut2 W e u)]
  nlinarith

end ZeroEstimates
