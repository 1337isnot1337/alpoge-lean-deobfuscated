/- Reading edition
Defines local pairings averaged over a finite renaming subgroup and proves geodesic
concavity, invariance, Lipschitz bounds, monotonicity under projection to fixed points,
and a formula for shifted averages at fixed points.
-/

module
public import P.AuxiliaryBounds.R.RotatedIndexElementGeometry
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles
public import P.PrimeCoordinates.F.FiniteStabilizerProjectionSampling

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

def groupAveragedPairing (G : Subgroup RenamingGroup) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : FrobeniusProjectiveFiltration p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t • ((g : RenamingGroup) • z)) w

def shiftedAveragedPairing (I₀ : Finset CoordSlot) (G : Subgroup RenamingGroup) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : FrobeniusProjectiveFiltration p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t • (u ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) w

variable {I₀ : Finset CoordSlot} {G : Subgroup RenamingGroup} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : FrobeniusProjectiveFiltration p W.M}

theorem averagedPairing_geodesicConcave : isGeodesicConcave (groupAveragedPairing G s t w) := by
  intro x y τ hτ
  unfold groupAveragedPairing
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun g _ => ?_
  have hc := ProjectiveFiltration.local_pairing_concave w (embed2 (K := PrimeFieldClosure p) p s) (t • ((g : RenamingGroup) • x)) (t • ((g : RenamingGroup) • y)) τ hτ
  rw [CompleteCATZeroSpace.smul_geodesic (g : RenamingGroup) x y hτ, MetricCone.smul_geodesic t _ _ hτ]
  exact hc

theorem averagedPairing_smul_invariant {g : RenamingGroup} (hg : g ∈ G) (z : W.M.F) : groupAveragedPairing G s t w (g • z) = groupAveragedPairing G s t w z := by
  unfold groupAveragedPairing
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]

theorem averagedPairing_sub_le_dist (z z' : W.M.F) :
    groupAveragedPairing G s t w z - groupAveragedPairing G s t w z' ≤ t * norm2 w * dist z z' := by
  unfold groupAveragedPairing
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * norm2 w * dist z z' : ℝ) := Finset.expect_le_expect fun g _ => by
        have h := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm w (embed2 (K := PrimeFieldClosure p) p s) (t • ((g : RenamingGroup) • z)) (t • ((g : RenamingGroup) • z'))
        rw [MetricCone.dist_smul_smul, _root_.dist_smul] at h
        calc _ ≤ (t : ℝ) * dist z z' * norm2 w := h
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem averagedPairing_le_proj (z : W.M.F) : groupAveragedPairing G s t w z ≤ groupAveragedPairing G s t w (Lift.subgroupProj G z) := by
  haveI : Nonempty W.M.F := ⟨0⟩
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : RenamingGroup)⟩
  have hlip : LipschitzWith (t * (norm2 w).toNNReal) (groupAveragedPairing G s t w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := averagedPairing_sub_le_dist (G := G) (s := s) (t := t) (w := w) a b
    have h2 := averagedPairing_sub_le_dist (G := G) (s := s) (t := t) (w := w) b a
    rw [dist_comm b a] at h2
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    rw [Real.coe_toNNReal _ (MetricCone.normOf_nonneg w)]
    exact ⟨h1, h2⟩
  have hK : ClosedConvexSet {y : W.M.F | groupAveragedPairing G s t w z ≤ groupAveragedPairing G s t w y} := by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, show groupAveragedPairing G s t w z ≤ groupAveragedPairing G s t w z from le_rfl⟩⟩
    have hc := averagedPairing_geodesicConcave (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    show groupAveragedPairing G s t w z ≤ _
    nlinarith
  have h0 : ∀ i ∈ (Finset.univ : Finset G), (0 : ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _i ∈ (Finset.univ : Finset G), (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hm := CompleteCATZeroSpace.barycenter_mem Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) h0 h1 hK
    fun g _ => by
      show groupAveragedPairing G s t w z ≤ groupAveragedPairing G s t w ((g : RenamingGroup) • z)
      rw [averagedPairing_smul_invariant g.2]
  rw [CompleteCATZeroSpace.orbit_barycenter_eq_proj_fixedPoints] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [hfix] at hm
  exact hm

theorem shiftedAveragedPairing_sub_le_dist (θ : ℝ≥0) (u u' : W.M.F) :
    shiftedAveragedPairing I₀ G s t w θ u - shiftedAveragedPairing I₀ G s t w θ u' ≤ t * norm2 w * dist u u' := by
  unfold shiftedAveragedPairing
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * norm2 w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : RenamingGroup) • indexElement W I₀)
        have h := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm w (embed2 (K := PrimeFieldClosure p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [MetricCone.dist_smul_smul] at h
        have h2 := MetricCone.dist_box_eq_of_compatible u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * norm2 w := h
          _ ≤ (t : ℝ) * dist u u' * norm2 w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (MetricCone.normOf_nonneg w)
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem shiftedAveraged_eq_of_fixed (hG : ∀ g ∈ G, rename2 g (restrictTo I₀) = restrictTo I₀) {u : W.M.F} (hu : Invariant2 (restrictTo I₀) u) (θ : ℝ≥0) :
    shiftedAveragedPairing I₀ G s t w θ u = groupAveragedPairing G s t w (u ⊞₂ θ • indexElement W I₀) := by
  unfold shiftedAveragedPairing groupAveragedPairing
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [box_smul_comm_of_fixed (hG g g.2) hu θ]

end ZeroEstimates
