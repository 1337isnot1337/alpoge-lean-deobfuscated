/- Reading edition
Passes squared distance inequalities for coordinatewise geodesic interpolation to the
ultralimit and combines them with completeness to obtain a complete CAT(0) space.
-/

module

public import P.Auxiliary.C.CompletenessOfScaledMetricUltralimits
public import P.Auxiliary.C.CATZeroGeodesicPointUniqueness
public import P.Auxiliary.C.CATZeroProjectionsAndBarycentersPart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MetricUltralimit2
open MetricUltralimit CompleteCATZeroSpace
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, CompleteCATZeroSpace (X i)]

omit [∀ i, CompleteCATZeroSpace (X i)] in
theorem tendsto_scaled_dist_sq (x y : BoundedUltralimitFamily 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendsto_dist_ultraproduct x y).pow 2

theorem exists_cat0_interpolant (x y : BoundedUltralimitFamily 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : BoundedUltralimitFamily 𝒰 X o s, ∀ i, z.val i = interp (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => interp (x.val i) (y.val i) t,
    bounded_of_scaled_dist_le x ((eventually_scaled_dist_le_dist_add_one x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, dist_left_geodesic _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem dist_sq_le_of_pointwise_geodesic (x y z : BoundedUltralimitFamily 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = interp (x.val i) (y.val i) t) (p : MetricUltralimit 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_scaled_dist_sq w z) ((((tendsto_scaled_dist_sq w x).const_mul (1 - t)).add
    ((tendsto_scaled_dist_sq w y).const_mul t)).sub ((tendsto_scaled_dist_sq x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (dist_sq_interp_le (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem complete_cat_zero_ultralimit : CompleteCATZeroSpace (MetricUltralimit 𝒰 X o s) where
  toCompleteSpace := complete_space_ultralimit
  exists_midpoint p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := exists_cat0_interpolant x y ht
    exact ⟨mk z, fun w => (dist_sq_le_of_pointwise_geodesic x y z ht hz w).trans_eq (by ring)⟩

end AuxiliaryTheory.MetricUltralimit2
