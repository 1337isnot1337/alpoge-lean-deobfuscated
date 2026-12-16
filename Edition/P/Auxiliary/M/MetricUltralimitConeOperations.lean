/- Reading edition
The ultralimit of metric cones based at zero is a metric cone. Norms scale by |s| and
pairings by s² in the limit. In complete CAT(0) fibers the box sum lifts pointwise.
-/

module

public import P.Auxiliary.M.MetricUltralimitGeometry
public import P.Auxiliary.M.MetricConeInnerProductsAndAddition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MetricUltralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricCone (X i)] {s : I → ℝ}
theorem eventually_bounded_smul (a : ℝ≥0) (x : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := MetricCone.normOf_smul a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def smulRepresentative (a : ℝ≥0) (x : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, eventually_bounded_smul a x⟩
private theorem dist_mk_smulRepresentative (a : ℝ≥0) (x y : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    dist (mk (smulRepresentative a x)) (mk (smulRepresentative a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (tendsto_dist_ultraproduct _ _) (((tendsto_dist_ultraproduct x y).const_mul (a : ℝ)).congr fun i => by
    simp only [smulRepresentative, MetricCone.dist_smul_smul]; ring)
theorem smul_eq_of_inseparable (a : ℝ≥0) (x y : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (smulRepresentative a x) = mk (smulRepresentative a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [dist_mk_smulRepresentative, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : MetricUltralimit 𝒰 X (fun _ => 0) s → MetricUltralimit 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (smulRepresentative a x)) (smul_eq_of_inseparable a)
def zeroPoint : MetricUltralimit 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem one_smul2 (x : MetricUltralimit 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  exact mk_eq_of_eventually_eq (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem mul_smul2 (a b : ℝ≥0) (x : MetricUltralimit 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  exact mk_eq_of_eventually_eq (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : MetricUltralimit 𝒰 X (fun _ => 0) s) : smul 0 x = zeroPoint := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  exact mk_eq_of_eventually_eq (.of_forall fun i => MetricCone.zero_smul2 (x.val i))
theorem dist_smul_smul2 (a : ℝ≥0) (x y : MetricUltralimit 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  obtain ⟨y, rfl⟩ := mk_surjective2 y
  exact dist_mk_smulRepresentative a x y
theorem dist_smul_same_point (a b : ℝ≥0) (x : MetricUltralimit 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x zeroPoint := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  exact tendsto_nhds_unique (tendsto_dist_ultraproduct (smulRepresentative a x) (smulRepresentative b x))
    (((tendsto_dist_ultraproduct x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [smulRepresentative, MetricCone.dist_scale]; ring)
end MetricUltralimit
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, MetricCone (X i)]
    (s : I → ℝ) : MetricCone (MetricUltralimit 𝒰 X (fun _ => 0) s) where
  zero := MetricUltralimit.zeroPoint
  smul := MetricUltralimit.smul
  one_smul := MetricUltralimit.one_smul2
  mul_smul := MetricUltralimit.mul_smul2
  zero_smul' := MetricUltralimit.zero_smul'
  dist_smul_smul2 := MetricUltralimit.dist_smul_smul2
  dist_scale := MetricUltralimit.dist_smul_same_point
namespace MetricUltralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricCone (X i)] {s : I → ℝ}
open MetricCone
theorem smul_mk2 (a : ℝ≥0) (x : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) : a • mk x = mk (smulRepresentative a x) := rfl
theorem zero_eq_mk2 : (0 : MetricUltralimit 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_scaled_norm (x : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * norm2 (x.val i)) 𝒰 (𝓝 (norm2 (mk x))) := tendsto_dist_ultraproduct x ⟨fun _ => 0, 0, by simp⟩
theorem tendsto_scaled_inner (x y : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * pairing2 (x.val i) (y.val i)) 𝒰 (𝓝 (pairing2 (mk x) (mk y))) := by
  refine (((((tendsto_scaled_norm x).pow 2).add ((tendsto_scaled_norm y).pow 2)).sub ((tendsto_dist_ultraproduct x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [pairing2, mul_pow, sq_abs]
  ring
theorem exists_box_representative [∀ i, CompleteCATZeroSpace (X i)] (x y : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    ∃ z : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s, (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  obtain ⟨m, hm⟩ := exists_cat0_interpolant x y (t := 1 / 2) (by norm_num)
  refine ⟨smulRepresentative 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, CompleteCATZeroSpace.mid, geodesic_mk_eq x y m (by norm_num) hm, smul_mk2]
end MetricUltralimit

end AuxiliaryTheory
