/- Reading edition
Defines vectors within distance η of their stabilizer projection, proves closure under box
sums, scaling and weakening, and establishes cancellation identities between partition
elements and translated index elements.
-/

module
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair
public import P.AuxiliaryBounds.S.SupportedIndexOrthogonality

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] (I₀ : Finset CoordSlot)

def nearFixed (η : ℝ) (u : W.M.F) : Prop := dist u (stabilizerProj (restrictTo I₀) u) ≤ η

variable {I₀}

theorem nearFixed_zero_of_fixed {u : W.M.F} (hu : Invariant2 (restrictTo I₀) u) : nearFixed I₀ 0 u := by
  have hc := stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo I₀)
  unfold nearFixed stabilizerProj
  rw [proj_eq_self (hc.1.closed_convex_nonempty hc.2) hu, dist_self]

theorem nearFixed.box {η η' : ℝ} {u u' : W.M.F} (hu : nearFixed I₀ η u) (hu' : nearFixed I₀ η' u') :
    nearFixed I₀ (η + η') (u ⊞₂ u') := by
  have hc := stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo I₀)
  have hC := hc.1.closed_convex_nonempty hc.2
  unfold nearFixed at *
  calc dist (u ⊞₂ u') (stabilizerProj (restrictTo I₀) (u ⊞₂ u'))
      ≤ dist (u ⊞₂ u') (stabilizerProj (restrictTo I₀) u ⊞₂ stabilizerProj (restrictTo I₀) u') :=
        dist_proj_le hC _ (hc.1.box _ (proj_mem hC u) _ (proj_mem hC u'))
    _ ≤ dist u (stabilizerProj (restrictTo I₀) u) + dist u' (stabilizerProj (restrictTo I₀) u') := MetricCone.dist_box_eq_of_compatible _ _ _ _
    _ ≤ η + η' := add_le_add hu hu'

theorem nearFixed.smul {η : ℝ} {u : W.M.F} (hu : nearFixed I₀ η u) (c : ℝ≥0) : nearFixed I₀ (c * η) (c • u) := by
  have hc := stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo I₀)
  have hC := hc.1.closed_convex_nonempty hc.2
  unfold nearFixed at *
  calc dist (c • u) (stabilizerProj (restrictTo I₀) (c • u)) ≤ dist (c • u) (c • stabilizerProj (restrictTo I₀) u) :=
        dist_proj_le hC _ (hc.1.smul c _ (proj_mem hC u))
    _ = c * dist u (stabilizerProj (restrictTo I₀) u) := MetricCone.dist_smul_smul c _ _
    _ ≤ c * η := mul_le_mul_of_nonneg_left hu c.coe_nonneg

theorem nearFixed.mono {η η' : ℝ} {u : W.M.F} (hu : nearFixed I₀ η u) (h : η ≤ η') : nearFixed I₀ η' u :=
  le_trans hu h

variable {g : RenamingGroup}

theorem partition_opposite_smul_indexElement (hg : rename2 g (restrictTo I₀) = restrictTo I₀) : Filtration2.IsOpposite (partitionValue W (restrictTo I₀)) (g • indexElement W I₀) := by
  have h := partition_index_opposite (W := W) I₀
  have e : g • partitionValue W (restrictTo I₀) = partitionValue W (restrictTo I₀) := by rw [smul_partitionElement g (Locality.loc_restrict I₀), hg]
  unfold Filtration2.IsOpposite at *
  rw [← e, ← smul_box2, h, action_zero]

theorem partition_index_compatible (hg : rename2 g (restrictTo I₀) = restrictTo I₀) {u : W.M.F} (hu : Invariant2 (restrictTo I₀) u) :
    Orthogonal2 (partitionValue W (restrictTo I₀)) (g • indexElement W I₀) u := by
  have hl : SupportedOn I₀ u := hu.supported_on_of_depends_on (Locality.restrict_dependsOn I₀)
  have hp : MetricCone.Orthogonal2 (partitionValue W (restrictTo I₀)) (indexElement W I₀) u := supportedOn_orthogonal hl
  have hu' : g • u = u := hu g hg
  have h2 : pairing2 u (indexElement W I₀) = pairing2 (g • u) (g • indexElement W I₀) := (inner_smul_smul2 g _ _).symm
  rw [hu'] at h2
  unfold MetricCone.Orthogonal2 at hp ⊢
  rw [← h2]
  exact hp

theorem box_smul_comm_of_fixed (hg : rename2 g (restrictTo I₀) = restrictTo I₀) {u : W.M.F} (hu : Invariant2 (restrictTo I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • indexElement W I₀) = g • (u ⊞₂ θ • indexElement W I₀) := by
  rw [smul_box2, hu g hg, smul_comm g θ (indexElement W I₀)]

theorem half_partition_absorb (hg : rename2 g (restrictTo I₀) = restrictTo I₀) {u : W.M.F} (hu : Invariant2 (restrictTo I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) ⊞₂ (1 / 2 + e) • (g • indexElement W I₀) = u ⊞₂ e • (g • indexElement W I₀) := by
  have h : partitionValue W (restrictTo I₀) ⊞₂ g • indexElement W I₀ = 0 := partition_opposite_smul_indexElement hg
  have hpu := partition_index_compatible hg hu
  have hF : MetricCone.Orthogonal2 (partitionValue W (restrictTo I₀)) (g • indexElement W I₀) (partitionValue W (restrictTo I₀)) := partition_index_compatible hg (partitionElement_fixedByStabilizer (Locality.loc_restrict I₀))
  have hx : MetricCone.Orthogonal2 (partitionValue W (restrictTo I₀)) (g • indexElement W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) :=
    Orthogonal2.box h hpu (hF.smul _)
  have h1 := (Orthogonal2.box_smul_add_and_cancel h hpu 0 (1 / 2)).2
  rw [zero_add, MetricCone.zero_smul2, MetricCone.box_zero] at h1
  have h' : g • indexElement W I₀ ⊞₂ partitionValue W (restrictTo I₀) = 0 := by rw [MetricCone.box_comm]; exact h
  have h2 := (Orthogonal2.box_smul_add_and_cancel h' hx.symm (1 / 2) e).1
  rw [← h2, h1]

end ZeroEstimates
