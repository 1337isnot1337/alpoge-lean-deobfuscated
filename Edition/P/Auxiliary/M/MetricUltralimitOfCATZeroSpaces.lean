/- Reading edition
Proves that metric ultralimits of complete CAT(0) spaces are complete CAT(0), describing
distances as ultralimits of scaled distances and lifting uniformly Lipschitz families and
geodesic interpolations to the limit.
-/

module

public import P.Auxiliary.M.MetricUltralimitConstruction
public import P.Auxiliary.C.CatZeroProjectionProperties
import P.Auxiliary.U.UltralimitCatZeroInheritance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, CompleteCATZeroSpace (X i)] (o : ∀ i, X i) (s : I → ℝ) : CompleteCATZeroSpace (MetricUltralimit 𝒰 X o s) :=
  GeodesicGeometry2.complete_geometry_ultralimit
namespace MetricUltralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)] {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem exists_hom_of_kernel_preserving (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : MetricUltralimit 𝒰 X o s → MetricUltralimit 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : BoundedUltralimitFamily 𝒰 X o s) (y : BoundedUltralimitFamily 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hf' : ∀ᶠ i in (𝒰 : Filter I), ∀ a b,
      |s i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b) :=
    Eventually.of_forall fun i a b => by
      calc |s i| * dist (f i a) (f i b) ≤ |s i| * (K * dist a b) :=
            mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)
        _ = K * (|s i| * dist a b) := by ring
  obtain ⟨F, hF, -, hEventuallyCongr⟩ := GeodesicGeometry2.exists_lipschitz_map_of_scaled_bound f K hf' ho
  exact ⟨F, hF, fun x y hxy => hEventuallyCongr x y (Eventually.of_forall hxy)⟩
theorem geodesic_mk_eq [∀ i, CompleteCATZeroSpace (X i)] (x y z : BoundedUltralimitFamily 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = CompleteCATZeroSpace.interp (x.val i) (y.val i) t) :
    CompleteCATZeroSpace.interp (mk x) (mk y) t = mk z :=
  (GeodesicGeometry2.eq_geodesic_of_dist_sq_le ht fun p => GeodesicGeometry2.dist_sq_le_of_pointwise_geodesic x y z ht h p).symm
theorem mk_surjective2 : Function.Surjective (mk : BoundedUltralimitFamily 𝒰 X o s → MetricUltralimit 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendsto_dist_ultraproduct (x y : BoundedUltralimitFamily 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) :=
  GeodesicGeometry2.tendsto_dist_ultraproduct x y
theorem mk_eq_iff_scaled_dist_tendsto_zero {x y : BoundedUltralimitFamily 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) :=
  GeodesicGeometry2.mk_eq_iff_scaled_dist_tendsto_zero
theorem mk_eq_of_eventually_eq {x y : BoundedUltralimitFamily 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) :
    mk x = mk y :=
  GeodesicGeometry2.mk_eq_of_eventually_eq h
theorem exists_lipschitz_map_of_scaled_bound {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : MetricUltralimit 𝒰 X o s → MetricUltralimit 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : BoundedUltralimitFamily 𝒰 X o s, ∃ y : BoundedUltralimitFamily 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : BoundedUltralimitFamily 𝒰 X o s) (y : BoundedUltralimitFamily 𝒰 Y o' s'),
        (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) → F (mk x) = mk y :=
  GeodesicGeometry2.exists_lipschitz_map_of_scaled_bound f K hf ho
theorem exists_cat0_interpolant [∀ i, CompleteCATZeroSpace (X i)] (x y : BoundedUltralimitFamily 𝒰 X o s) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : BoundedUltralimitFamily 𝒰 X o s, ∀ i, z.val i = CompleteCATZeroSpace.interp (x.val i) (y.val i) t :=
  GeodesicGeometry2.exists_cat0_interpolant x y ht
end MetricUltralimit

end AuxiliaryTheory
