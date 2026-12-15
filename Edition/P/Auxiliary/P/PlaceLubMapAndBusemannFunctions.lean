/- Reading edition
Packages a lattice with a continuous least-upper-bound map into a closed convex set,
proves it is one-Lipschitz, height-preserving and geodesic along rays, and studies
associated centered Busemann functions.
-/

module
public import P.Auxiliary.E.EquivariantModelPermutationAction
public import P.Auxiliary.S.ShiftDataRealizationExists
public import P.Auxiliary.R.ReductionsOfClosedTheoriesAndLiftedActions
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
import P.Auxiliary.B.BusemannSlopeHeightIntegral

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem Closed2.exists_continuous_lub_map (T : Closed2) {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : mass2 𝔏 = 1) (placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit)
    (pure : ∀ S, T.isIntegralSaturated (placeImage S)) (valFrobenius : ∀ S, T.growthRate (placeImage S) = val S) :
    ∃ lubMap : Filtration2 𝔏 → T.toMeasuredLattice.X, Continuous lubMap ∧ ∀ y : Filtration2 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (placeImage (y.step β))) (lubMap y).pt.1 :=
  Closed2.PureLift.exists_continuous_lub_map ⟨hm, placeImage, pure, valFrobenius⟩

structure IndexSet (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  T : Closed2
  mass_eq_one : mass2 𝔏 = 1
  placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit
  pure : ∀ S, T.isIntegralSaturated (placeImage S)
  valFrobenius : ∀ S, T.growthRate (placeImage S) = val S
  B : Set T.toMeasuredLattice.X
  closed_convex_nonempty : ClosedConvexSet B
  lubMap : Filtration2 𝔏 → T.toMeasuredLattice.X
  lifted_point_mem_C : ∀ y, lubMap y ∈ B
  lubContinuous : Continuous lubMap
  lubMapSpec : ∀ y : Filtration2 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (placeImage (y.step β))) (lubMap y).pt.1

namespace IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)
def volume3 (n : v.T.toMeasuredLattice.X) : ℝ := v.T.toMeasuredLattice.volume3 n.pt.1
def nu2 (y : Filtration2 𝔏) : v.T.toMeasuredLattice.X := v.lubMap y.center2
def b (y : Filtration2 𝔏) (n : v.T.toMeasuredLattice.X) : ℝ := busemannSlope (fun ξ : ℝ≥0 => v.nu2 (ξ • y)) n
def mkUniv (T : Closed2) (hm : mass2 𝔏 = 1) (placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit)
    (pure : ∀ S, T.isIntegralSaturated (placeImage S)) (valFrobenius : ∀ S, T.growthRate (placeImage S) = val S) : IndexSet 𝔏 where
  T := T
  mass_eq_one := hm
  placeImage := placeImage
  pure := pure
  valFrobenius := valFrobenius
  B := Set.univ
  closed_convex_nonempty := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨ImportedChain.o, trivial⟩⟩
  lubMap := (T.exists_continuous_lub_map hm placeImage pure valFrobenius).choose
  lifted_point_mem_C _ := trivial
  lubContinuous := (T.exists_continuous_lub_map hm placeImage pure valFrobenius).choose_spec.1
  lubMapSpec := (T.exists_continuous_lub_map hm placeImage pure valFrobenius).choose_spec.2

open Closed2.PureLift

private def pre : v.T.PureLift 𝔏 := ⟨v.mass_eq_one, v.placeImage, v.pure, v.valFrobenius⟩

private theorem pre_spec {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite) : v.pre.IsEnvelope y.step (v.lubMap y).pt.1 :=
  v.lubMapSpec y hy

private theorem eq_of_eq_on_finite {Y : Type} [MetricSpace Y] {f g : Filtration2 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : Filtration2 𝔏, (Set.range y.step).Finite → f y = g y) (y : Filtration2 𝔏) : f y = g y :=
  congrFun (hf.ext_on Filtration2.dense_finite_range hg h) y

theorem lift_top2 : v.placeImage ⊤ = v.T.o := Closed2.PureLift.lift_top2 v.pre
theorem lift_bot : v.placeImage ⊥ = ⊥ := Closed2.PureLift.lift_bot v.pre

theorem lipschitz_map2 : LipschitzWith 1 v.lubMap :=
  LipschitzWith.mk_one <| isClosed_property2 (p := fun a a' => dist (v.lubMap a) (v.lubMap a') ≤ dist a a')
    Filtration2.dense_finite_range.denseRange_val
    (isClosed_le ((v.lubContinuous.comp continuous_fst).dist (v.lubContinuous.comp continuous_snd)) continuous_dist)
    fun a a' => (v.pre_spec a.2).dist_le2 (v.pre_spec a'.2) (Filtration2.boundedStep_of_finite_range a.2) (Filtration2.boundedStep_of_finite_range a'.2)

private theorem dist_lub_map_le (a b : Filtration2 𝔏) : dist (v.lubMap a) (v.lubMap b) ≤ dist a b := by
  simpa using v.lipschitz_map2.dist_le_mul a b

private theorem map_zero4 : v.lubMap 0 = ImportedChain.o :=
  point_ext ((IsLUB.unique (v.pre_spec Filtration2.finite_range_zero) envelope_zero).trans origin_point.symm)

private theorem dist_map_origin (y : Filtration2 𝔏) : dist (v.lubMap y) ImportedChain.o = norm2 y :=
  eq_of_eq_on_finite (v.lubContinuous.dist continuous_const)
    (continuous_id.dist continuous_const) (fun _ hy => (v.pre_spec hy).dist_origin (Filtration2.boundedStep_of_finite_range hy)) y

private theorem ray_map (y : Filtration2 𝔏) : isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.lubMap (ξ • y)) (norm2 y) := fun s t => by
  refine le_antisymm ((v.dist_lub_map_le _ _).trans_eq (MetricCone.smul_ray_constant_speed y s t)) ?_
  have h := abs_dist_sub_le (v.lubMap (s • y)) (v.lubMap (t • y)) ImportedChain.o
  rwa [v.dist_map_origin, v.dist_map_origin, MetricCone.normOf_smul, MetricCone.normOf_smul, ← sub_mul, abs_mul,
    abs_of_nonneg (MetricCone.normOf_nonneg y), mul_comm] at h

private theorem map_smul5 (ξ : ℝ≥0) (y : Filtration2 𝔏) : v.nu2 (ξ • y) = v.lubMap (ξ • y.center2) :=
  congrArg v.lubMap (Filtration2.truncation_smul ξ y)

private theorem ray_center (y : Filtration2 𝔏) : isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.nu2 (ξ • y)) (norm2 y.center2) := by
  simpa only [v.map_smul5] using v.ray_map y.center2

private theorem center_zero_smul (y : Filtration2 𝔏) : v.nu2 ((0 : ℝ≥0) • y) = ImportedChain.o := by
  rw [v.map_smul5, MetricCone.zero_smul', v.map_zero4]

private theorem busemann_eq_centered_ray (y : Filtration2 𝔏) (n : v.T.toMeasuredLattice.X) :
    v.b y n = busemannSlope (fun ξ : ℝ≥0 => v.lubMap (ξ • y.center2)) n :=
  congrArg (busemannSlope · n) (funext fun ξ => v.map_smul5 ξ y)

theorem height_map2 (y : Filtration2 𝔏) : v.volume3 (v.lubMap y) = y.mean2 :=
  eq_of_eq_on_finite (f := fun y => v.volume3 (v.lubMap y)) (ImportedChain.continuous_volume.comp v.lubContinuous) Filtration2.continuous_degree
    (fun y hy => by rw [volume3, (v.pre_spec hy).volume3 (Filtration2.boundedStep_of_finite_range hy), (Filtration2.boundedStep_of_finite_range hy).state_comparison_of_same_subset]) y

theorem map_shift (y : Filtration2 𝔏) (c : ℝ) : (v.lubMap (y.translate2 c)).pt.1 = v.T.scale2 (-c) (v.lubMap y).pt.1 := by
  have e : v.lubMap (y.translate2 c) = (v.lubMap y).shift c := by
    refine eq_of_eq_on_finite (f := fun y => v.lubMap (y.translate2 c)) (g := fun y => (v.lubMap y).shift c)
      (v.lubContinuous.comp (Filtration2.isometry_shift c).continuous)
      ((Isometry.of_dist_eq fun F G => ImportedChain.dist_shift_shift c F G).continuous.comp v.lubContinuous) (fun y hy => ?_) y
    refine point_ext (IsLUB.unique (v.pre_spec (Filtration2.finite_range_shift hy c)) ?_)
    rw [ImportedChain.shifted_point_eq, shift_coe]
    exact (v.pre_spec hy).scale2 (Filtration2.boundedStep_of_finite_range hy) c
  rw [e, ImportedChain.shifted_point_eq, shift_coe]

theorem center_pt (y : Filtration2 𝔏) : (v.nu2 y).pt.1 = v.T.scale2 y.mean2 (v.lubMap y).pt.1 := by
  show (v.lubMap (y.translate2 (-y.mean2))).pt.1 = _
  rw [map_shift, neg_neg]

theorem center_zero : v.nu2 0 = ImportedChain.o := (congrArg v.lubMap Filtration2.truncation_zero).trans v.map_zero4

theorem center_mem (y : Filtration2 𝔏) : v.nu2 y ∈ v.B := v.lifted_point_mem_C _

theorem height_origin : v.volume3 ImportedChain.o = 0 := by rw [← v.map_zero4, height_map2, Filtration2.first_moment_eq_zero2]

theorem busemann_eq_integral (y : Filtration2 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.volume3 n = 0) :
    v.b y n = ∫ β, v.T.heightAt (v.placeImage (y.step β)) n.pt.1 := by
  have hc : (Set.range y.center2.step).Finite := Filtration2.finite_range_shift hy _
  have hPointValueZero : v.T.toMeasuredLattice.volume3 n.pt.1 = 0 := h0
  rw [v.busemann_eq_centered_ray, rayPairing_eq_integral_heightIntegrand (P := v.pre) hc (fun ξ => v.pre_spec (Filtration2.finite_range_smul hc ξ))
    (v.ray_map y.center2) (by rw [MetricCone.zero_smul', v.map_zero4]) n]
  simp only [heightIntegrand, Filtration2.center2, Filtration2.step_translate, hPointValueZero, ite_self, sub_zero]
  exact integral_sub_right_eq_self (fun β => v.T.heightAt (v.placeImage (y.step β)) n.pt.1) (-y.mean2)

theorem center_properties (y y' : Filtration2 𝔏) : dist (v.nu2 y) (v.nu2 y') ≤ dist y.center2 y'.center2 ∧ v.volume3 (v.nu2 y) = 0 ∧
    isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.nu2 (ξ • y)) (norm2 y.center2) ∧ v.nu2 ((0 : ℝ≥0) • y) = ImportedChain.o ∧
    ∀ n n', v.volume3 n = 0 → v.volume3 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.center2 y'.center2 * dist n n' := by
  refine ⟨v.dist_lub_map_le _ _, (v.height_map2 _).trans (Filtration2.degree_truncation v.mass_eq_one _), v.ray_center y, v.center_zero_smul y,
    fun n n' _ _ => (v.ray_center y).abs_rayPairing_sub_sub_le (v.ray_center y') (fun t => ?_) n n'⟩
  rw [v.map_smul5, v.map_smul5, mul_comm, ← MetricCone.dist_smul_smul2]
  exact v.dist_lub_map_le _ _

theorem busemann_origin (y : Filtration2 𝔏) : v.b y ImportedChain.o = 0 := by
  rw [b, ← v.center_zero_smul y]
  exact rayPairing_basepoint _

theorem busemann_smul_shift (ξ : ℝ≥0) (c : ℝ) (y : Filtration2 𝔏) (n) : v.b ((ξ • y).translate2 c) n = ξ * v.b y n := by
  rw [v.busemann_eq_centered_ray, v.busemann_eq_centered_ray, Filtration2.truncation_translate v.mass_eq_one, Filtration2.truncation_smul,
    ← isConstSpeedGeodesic.rayPairing_reparametrize (v.ray_map y.center2) ξ n]
  simp only [mul_smul]

theorem busemann_regular (y : Filtration2 𝔏) : isGeodesicConcave (v.b y) := by
  unfold b
  exact ray_limit_of_bound (v.ray_center y)

theorem abs_busemann_le (y : Filtration2 𝔏) (n) : |v.b y n| ≤ norm2 y.center2 * dist n ImportedChain.o := by
  simpa only [← b.eq_1, busemann_origin, sub_zero] using (v.ray_center y).abs_rayPairing_sub_le n ImportedChain.o

theorem dist_center_origin (y : Filtration2 𝔏) : dist (v.nu2 y) ImportedChain.o = norm2 y.center2 := v.dist_map_origin y.center2

theorem volume_level_set_convex : ClosedConvexSet {n ∈ v.B | v.volume3 n = 0} :=
  v.closed_convex_nonempty.inter2 (ImportedChain.volume_level_set_convex ⟨ImportedChain.o, v.height_origin⟩)
    ⟨ImportedChain.o, v.center_zero ▸ v.center_mem 0, v.height_origin⟩

private theorem gram_le_lub_map_pairing (u w : Filtration2 𝔏) : pairing2 u w ≤ busemannSlope (fun ξ : ℝ≥0 => v.lubMap (ξ • u)) (v.lubMap w) := by
  have hUAux := v.ray_map u
  have lim := (tendsto_const_div_two_mul (norm2 w ^ 2)).const_sub (pairing2 u w)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (hUAux.tendsto_rayPairingApprox _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have sq := pow_le_pow_left₀ dist_nonneg (v.dist_lub_map_le w (t • u)) 2
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner w, MetricCone.normOf_smul, MetricCone.inner_smul_right2, MetricCone.inner_comm w u] at sq
  rw [rayPairingApprox, isConstSpeedGeodesic.dist_zero_left2 hUAux, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

theorem inner_le_busemann (y z : Filtration2 𝔏) : pairing2 y.center2 z.center2 ≤ v.b y (v.nu2 z) ∧ ∀ n, v.volume3 n = 0 →
    dist n (v.nu2 y) ^ 2 ≤ dist n ImportedChain.o ^ 2 + norm2 y.center2 ^ 2 - 2 * v.b y n :=
  ⟨v.busemann_eq_centered_ray y _ ▸ v.gram_le_lub_map_pairing _ _, fun n _ => by
    simpa only [one_smul, v.center_zero_smul, ← b.eq_1] using (v.ray_center y).dist_sq_at_one_le n⟩

theorem center_equivariant (g : v.T.toMeasuredLattice.X → v.T.toMeasuredLattice.X) (hg : Isometry g) (γ : Filtration2 𝔏 → Filtration2 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.center2 = (γ y).center2)
    (h : ∀ y, (Set.range y.step).Finite → v.lubMap (γ y) = g (v.lubMap y)) (y : Filtration2 𝔏) (n) :
    v.nu2 (γ y) = g (v.nu2 y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hu : ∀ w, v.nu2 (γ w) = g (v.nu2 w) := fun w => (congrArg v.lubMap (hc w)).symm.trans
    (eq_of_eq_on_finite (v.lubContinuous.comp hγ) (hg.continuous.comp v.lubContinuous) h _)
  refine ⟨hu y, ?_⟩
  simp only [b, ← hs, hu]
  exact rayPairing_isometry hg _ n
end IndexSet

end AuxiliaryTheory
