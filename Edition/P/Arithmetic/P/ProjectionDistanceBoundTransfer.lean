/- Reading edition
Proves that nonempty distance sublevel sets of the isometry S.pushforward are closed
and geodesically convex via dist_sq_interp_le, then proves StabilizerProjectionBound
by transferring an orbitwise bound to the stabilizer projection.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.S.StabilizerAndSupportProjections

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

namespace StabilizerProjectionBound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n : ℕ} {lam η : ℝ}

theorem dist_pushforward_sublevel_closedConvex (S : TowerTransport target3 n lam η) (r : target3.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.pushforward y) ≤ e) : NonemptyClosedConvexSet {v : S.W.M.F | dist r (S.pushforward v) ≤ e} := by
  have iso : Isometry S.pushforward := FiniteRankModel.mapFiltration_isometry S.φ S.size2
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [isometry_map_geodesic iso a b ht]
  have cn := dist_sq_interp_le (S.pushforward a) (S.pushforward b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (interp (S.pushforward a) (S.pushforward b) t) ^ 2 ≤ e ^ 2 := by
    have hDistASqLe := pow_le_pow_left₀ dist_nonneg ha 2
    have hDistBSqLe := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.pushforward a) (S.pushforward b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end StabilizerProjectionBound

theorem preserve_distance_under_projection : StabilizerProjectionBound := by
  intro p _ _ target3 n lam η e Γ Δ S Z T y r hZLoc hT hy h
  obtain ⟨I, hI⟩ := hZLoc
  obtain ⟨J, hJSpec⟩ := hT
  have one : dist r (S.pushforward y) ≤ e := by simpa using h 1 rfl
  exact EquivariantIndependence.stabilizerProj_mem_of_orbit_subset (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.supported_on_of_depends_on hJSpec).mono Finset.subset_union_right)
    (StabilizerProjectionBound.dist_pushforward_sublevel_closedConvex S r one) fun g _ hg _ _ => h g hg

end ArithmeticCore.E.PreliminaryApproximation
