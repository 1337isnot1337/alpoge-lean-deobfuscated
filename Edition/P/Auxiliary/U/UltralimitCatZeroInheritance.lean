/- Reading edition
Shows that an ultralimit of spaces with geodesic interpolation satisfying the CAT(0)
squared-distance inequality is again a complete CAT(0) space, by passing interpolation and
comparison estimates to the limit.
-/

module

public import P.Auxiliary.U.UltralimitCompleteness
public import P.Auxiliary.G.GeodesicPointCharacterization
public import P.Auxiliary.C.CatZeroProjectionProperties

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeodesicGeometry2
open MetricUltralimit CompleteCATZeroSpace
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
  {s : I → ℝ}
variable [∀ i, CompleteCATZeroSpace (X i)]

omit [∀ i, CompleteCATZeroSpace (X i)] in
theorem tendsto_scaled_dist_sq (x y : BoundedUltralimitFamily 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰
      (𝓝 (dist (mk x) (mk y) ^ 2)) :=
  ((tendsto_dist_ultraproduct x y).pow 2).congr fun i => by rw [mul_pow, sq_abs]

theorem exists_cat0_interpolant (x y : BoundedUltralimitFamily 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : BoundedUltralimitFamily 𝒰 X o s, ∀ i, z.val i = interp (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => interp (x.val i) (y.val i) t,
    bounded_of_scaled_dist_le x (D := dist (mk x) (mk y) + 1) ((eventually_scaled_dist_le_dist_add_one x y).mono fun i hi => ?_)⟩,
    fun _ => rfl⟩
  rw [dist_comm, dist_left_geodesic _ _ ht]
  calc |s i| * (t * dist (x.val i) (y.val i)) ≤ |s i| * dist (x.val i) (y.val i) := by
        gcongr; exact mul_le_of_le_one_left dist_nonneg ht.2
    _ ≤ _ := hi

theorem dist_sq_le_of_pointwise_geodesic (x y z : BoundedUltralimitFamily 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = interp (x.val i) (y.val i) t) (p : MetricUltralimit 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 -
        t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ : ∃ w : BoundedUltralimitFamily 𝒰 X o s, MetricUltralimit.mk w = p := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_scaled_dist_sq w z)
    ((((tendsto_scaled_dist_sq w x).const_mul (1 - t)).add ((tendsto_scaled_dist_sq w y).const_mul t)).sub
      ((tendsto_scaled_dist_sq x y).const_mul (t * (1 - t)))) fun i => ?_
  have hCoordRelation := dist_sq_interp_le (x.val i) (y.val i) (w.val i) ht
  rw [← h i] at hCoordRelation
  have := mul_le_mul_of_nonneg_left hCoordRelation (sq_nonneg (s i))
  linarith

theorem complete_geometry_ultralimit : CompleteCATZeroSpace (MetricUltralimit 𝒰 X o s) := by
  refine { toCompleteSpace := complete_space_ultralimit, exists_midpoint := fun x y => ?_ }
  obtain ⟨x, rfl⟩ : ∃ x' : BoundedUltralimitFamily 𝒰 X o s, MetricUltralimit.mk x' = x := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ : ∃ y' : BoundedUltralimitFamily 𝒰 X o s, MetricUltralimit.mk y' = y := SeparationQuotient.surjective_mk y
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  obtain ⟨z, hz⟩ := exists_cat0_interpolant x y ht
  refine ⟨mk z, fun p => ?_⟩
  have := dist_sq_le_of_pointwise_geodesic x y z ht hz p
  linarith

end AuxiliaryTheory.GeodesicGeometry2
