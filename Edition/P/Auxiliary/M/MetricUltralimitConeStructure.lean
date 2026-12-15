/- Reading edition
Lifts nonnegative scalar multiplication to metric ultralimits, verifies the cone metric
laws, and establishes convergence formulas for scaled norms and Gram pairings.
-/

module

public import P.Auxiliary.M.MetricUltralimitOfCATZeroSpaces
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MetricUltralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricCone (X i)] {s : I → ℝ}
theorem eventually_bounded_smul (a : ℝ≥0) (x : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h := MetricCone.normOf_smul a (x.val i)
  simp only [MetricCone.norm2] at h
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def smulRepresentative (a : ℝ≥0) (x : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, eventually_bounded_smul a x⟩
private theorem dist_mk_smulRepresentative (a : ℝ≥0) (x y : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    dist (mk (smulRepresentative a x)) (mk (smulRepresentative a y)) = a * dist (mk x) (mk y) := by
  refine tendsto_nhds_unique (tendsto_dist_ultraproduct _ _) (((tendsto_dist_ultraproduct x y).const_mul (a : ℝ)).congr
    fun i => ?_)
  show _ = |s i| * dist (a • x.val i) (a • y.val i)
  rw [MetricCone.dist_smul_smul]
  ring
theorem smul_eq_of_inseparable (a : ℝ≥0) (x y : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (smulRepresentative a x) = mk (smulRepresentative a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  rw [← dist_eq_zero, dist_mk_smulRepresentative, hxy, dist_self, mul_zero]
def smul (a : ℝ≥0) : MetricUltralimit 𝒰 X (fun _ => 0) s → MetricUltralimit 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (smulRepresentative a x)) (smul_eq_of_inseparable a)
def topPath : MetricUltralimit 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem one_smul2 (x : MetricUltralimit 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  show mk (smulRepresentative 1 x) = mk x
  exact mk_eq_of_eventually_eq (Eventually.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem mul_smul2 (a b : ℝ≥0) (x : MetricUltralimit 𝒰 X (fun _ => 0) s) :
    smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  show mk (smulRepresentative (a * b) x) = mk (smulRepresentative a (smulRepresentative b x))
  exact mk_eq_of_eventually_eq (Eventually.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : MetricUltralimit 𝒰 X (fun _ => 0) s) : smul 0 x = topPath := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  show mk (smulRepresentative 0 x) = mk ⟨fun _ => 0, 0, by simp⟩
  exact mk_eq_of_eventually_eq (Eventually.of_forall fun i => MetricCone.zero_smul' (x.val i))
theorem dist_smul_smul2 (a : ℝ≥0) (x y : MetricUltralimit 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  obtain ⟨y, rfl⟩ := mk_surjective2 y
  exact dist_mk_smulRepresentative a x y
theorem dist_smul_same_point (a b : ℝ≥0) (x : MetricUltralimit 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x topPath := by
  obtain ⟨x, rfl⟩ := mk_surjective2 x
  refine tendsto_nhds_unique (tendsto_dist_ultraproduct (smulRepresentative a x) (smulRepresentative b x))
    (((tendsto_dist_ultraproduct x ⟨fun _ => 0, 0, by simp⟩).const_mul _).congr fun i => ?_)
  show |(a:ℝ) - b| * (|s i| * dist (x.val i) 0) = |s i| * dist (a • x.val i) (b • x.val i)
  rw [MetricCone.dist_scale]
  ring
end MetricUltralimit
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, MetricCone (X i)]
    (s : I → ℝ) : MetricCone (MetricUltralimit 𝒰 X (fun _ => 0) s) where
  zero := MetricUltralimit.topPath
  smul := MetricUltralimit.smul
  one_smul := MetricUltralimit.one_smul2
  mul_smul := MetricUltralimit.mul_smul2
  zero_smul' := MetricUltralimit.zero_smul'
  dist_smul_smul2 := MetricUltralimit.dist_smul_smul2
  dist_scale := MetricUltralimit.dist_smul_same_point
namespace MetricUltralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricCone (X i)] {s : I → ℝ}
open MetricCone
theorem smul_mk2 (a : ℝ≥0) (x : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) : a • mk x = mk (smulRepresentative a x) := rfl
theorem zero_eq_mk2 : (0 : MetricUltralimit 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_scaled_norm (x : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * norm2 (x.val i)) 𝒰 (𝓝 (norm2 (mk x))) := by
  simp only [norm2]
  rw [zero_eq_mk2]
  exact tendsto_dist_ultraproduct x _
theorem tendsto_scaled_inner (x y : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * pairing2 (x.val i) (y.val i)) 𝒰 (𝓝 (pairing2 (mk x) (mk y))) := by
  have h := ((((tendsto_scaled_norm x).pow 2).add ((tendsto_scaled_norm y).pow 2)).sub
    ((tendsto_dist_ultraproduct x y).pow 2)).div_const 2
  refine h.congr fun i => ?_
  simp only [pairing2, mul_pow, sq_abs]
  ring
theorem exists_box_representative [∀ i, CompleteCATZeroSpace (X i)] (x y : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s) :
    ∃ z : BoundedUltralimitFamily 𝒰 X (fun _ => 0) s,
      (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨m, hm⟩ := exists_cat0_interpolant x y ht
  refine ⟨smulRepresentative 2 m, fun i => ?_, ?_⟩
  · show (2 : ℝ≥0) • m.val i = (2 : ℝ≥0) • CompleteCATZeroSpace.interp (x.val i) (y.val i) (1 / 2)
    rw [hm]
  · show (2 : ℝ≥0) • CompleteCATZeroSpace.interp (mk x) (mk y) (1 / 2) = mk (smulRepresentative 2 m)
    rw [geodesic_mk_eq x y m ht hm]
    rfl
end MetricUltralimit

end AuxiliaryTheory
