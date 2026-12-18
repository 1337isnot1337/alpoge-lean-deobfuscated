/- Reading edition
A FiltrationPlace lifts a filtration by a 1-Lipschitz map. Its centeredLift defines the Busemann
slope b along a geodesic ray. Prove equivariance, geodesic concavity and pairing bounds, then
give the integral formula for finite-range filtrations at points of relativeVolume zero.
-/

module

public import P.Auxiliary.E.EquivariantFiltrationModelErgodicity
public import P.Auxiliary.S.ShiftDataRealNonempty
public import P.Auxiliary.C.ClosedSystemReductionAndGroupActions
public import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems
import P.Auxiliary.E.EnvelopeRayPairingIntegral

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem Closed2.exists_continuous_lub_map (T : Closed2) {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : mass2 𝔏 =
    1) (placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit)
    (pure : ∀ S, T.isIntegralSaturated (placeImage S)) (growthRate_placeImage : ∀ S, T.growthRate (placeImage S) = val S) :
    ∃ filtrationLift : Filtration2 𝔏 → T.toMeasuredLattice.X, Continuous filtrationLift ∧ ∀ y : Filtration2 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (placeImage (y.step β))) (filtrationLift y).pt.1 :=
  Closed2.PureLift.exists_continuous_lub_map ⟨hm, placeImage, pure, growthRate_placeImage⟩

structure FiltrationPlace (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  T : Closed2
  mass_eq_one : mass2 𝔏 = 1
  placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit
  pure : ∀ S, T.isIntegralSaturated (placeImage S)
  growthRate_placeImage : ∀ S, T.growthRate (placeImage S) = val S
  B : Set T.toMeasuredLattice.X
  closed_convex_nonempty : NonemptyClosedConvexSet B
  filtrationLift : Filtration2 𝔏 → T.toMeasuredLattice.X
  filtrationLift_mem_B : ∀ y, filtrationLift y ∈ B
  continuous_filtrationLift : Continuous filtrationLift
  filtrationLift_isLUB : ∀ y : Filtration2 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (placeImage (y.step β))) (filtrationLift y).pt.1

namespace FiltrationPlace
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : FiltrationPlace 𝔏)
def relativeVolume (n : v.T.toMeasuredLattice.X) : ℝ := v.T.toMeasuredLattice.relativeVolume n.pt.1
def centeredLift (y : Filtration2 𝔏) : v.T.toMeasuredLattice.X := v.filtrationLift y.centerByFirstMoment
def b (y : Filtration2 𝔏) (n : v.T.toMeasuredLattice.X) : ℝ := busemannSlope (fun ξ : ℝ≥0 => v.centeredLift (ξ • y)) n
def ofPlaceImage (T : Closed2) (hm : mass2 𝔏 = 1) (placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit)
    (pure : ∀ S, T.isIntegralSaturated (placeImage S)) (growthRate_placeImage : ∀ S, T.growthRate (placeImage S) = val S) : FiltrationPlace 𝔏 where
  T := T
  mass_eq_one := hm
  placeImage := placeImage
  pure := pure
  growthRate_placeImage := growthRate_placeImage
  B := Set.univ
  closed_convex_nonempty := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨IntegrableChain.o, trivial⟩⟩
  filtrationLift := (T.exists_continuous_lub_map hm placeImage pure growthRate_placeImage).choose
  filtrationLift_mem_B _ := trivial
  continuous_filtrationLift := (T.exists_continuous_lub_map hm placeImage pure growthRate_placeImage).choose_spec.1
  filtrationLift_isLUB := (T.exists_continuous_lub_map hm placeImage pure growthRate_placeImage).choose_spec.2

open Closed2.PureLift
private def pre : v.T.PureLift 𝔏 := ⟨v.mass_eq_one, v.placeImage, v.pure, v.growthRate_placeImage⟩
private theorem filtrationLift_isEnvelope {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite) : v.pre.IsEnvelope y.step (v.filtrationLift y).pt.1 :=
  v.filtrationLift_isLUB y hy
private theorem eq_of_eq_on_finite_range {Y : Type} [MetricSpace Y] {f g : Filtration2 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : Filtration2 𝔏, (Set.range y.step).Finite → f y = g y) (y : Filtration2 𝔏) : f y = g y :=
  congrFun (hf.ext_on Filtration2.dense_finite_range hg h) y

theorem lift_top2 : v.placeImage ⊤ = v.T.o := v.pre.lift_top2
theorem lift_bot : v.placeImage ⊥ = ⊥ := v.pre.lift_bot
theorem lipschitz_filtrationLift : LipschitzWith 1 v.filtrationLift := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : Filtration2 𝔏 × Filtration2 𝔏 | dist (v.filtrationLift p.1) (v.filtrationLift p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.continuous_filtrationLift.comp continuous_fst).dist (v.continuous_filtrationLift.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (Filtration2.dense_finite_range.prod Filtration2.dense_finite_range (y, y'))
  exact (v.filtrationLift_isEnvelope hp.1).dist_le2 (v.filtrationLift_isEnvelope hp.2) (Filtration2.boundedStep_of_finite_range hp.1)
      (Filtration2.boundedStep_of_finite_range hp.2)
theorem relativeVolume_filtrationLift (y : Filtration2 𝔏) : v.relativeVolume (v.filtrationLift y) = y.firstMoment :=
  eq_of_eq_on_finite_range (IntegrableChain.continuous_volume.comp v.continuous_filtrationLift) Filtration2.continuous_firstMoment (fun _ hz =>
    ((v.filtrationLift_isEnvelope hz).volume3 (Filtration2.boundedStep_of_finite_range hz)).trans
        (Filtration2.boundedStep_of_finite_range hz).firstMoment_eq_integral_level.symm) y
theorem filtrationLift_translate (y : Filtration2 𝔏) (c : ℝ) : (v.filtrationLift (y.translate2 c)).pt.1 = v.T.scale2 (-c) (v.filtrationLift y).pt.1 := by
  have iso : Isometry (IntegrableChain.shift c : v.T.toMeasuredLattice.X → _) := Isometry.of_dist_eq (IntegrableChain.dist_shift_shift c)
  have e : v.filtrationLift (y.translate2 c) = (v.filtrationLift y).shift c := by
    refine eq_of_eq_on_finite_range (v.continuous_filtrationLift.comp (Filtration2.isometry_shift c).continuous) (iso.continuous.comp v.continuous_filtrationLift)
      (fun z hz => point_ext ?_) y
    exact ((v.filtrationLift_isEnvelope (Filtration2.finite_range_shift hz c)).unique ((v.filtrationLift_isEnvelope hz).scale2
        (Filtration2.boundedStep_of_finite_range hz) c)).trans
      (shift_coe c _).symm
  rw [e, IntegrableChain.shift_pt, shift_coe]
theorem centeredLift_point (y : Filtration2 𝔏) : (v.centeredLift y).pt.1 = v.T.scale2 y.firstMoment (v.filtrationLift y).pt.1 := by
  rw [centeredLift, Filtration2.centerByFirstMoment, filtrationLift_translate, neg_neg]
private theorem filtrationLift_zero : v.filtrationLift 0 = IntegrableChain.o :=
  point_ext (((v.filtrationLift_isEnvelope Filtration2.finite_range_zero).unique envelope_zero).trans origin_point.symm)
theorem centeredLift_zero : v.centeredLift 0 = IntegrableChain.o := by rw [centeredLift, Filtration2.centerByFirstMoment_zero, filtrationLift_zero]
theorem centeredLift_mem_B (y : Filtration2 𝔏) : v.centeredLift y ∈ v.B := v.filtrationLift_mem_B _
theorem height_origin : v.relativeVolume IntegrableChain.o = 0 := v.T.toMeasuredLattice.height_origin Unit

private theorem dist_filtrationLift_origin (y : Filtration2 𝔏) : dist (v.filtrationLift y) IntegrableChain.o = norm2 y :=
  eq_of_eq_on_finite_range (v.continuous_filtrationLift.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.filtrationLift_isEnvelope hz).dist_origin (Filtration2.boundedStep_of_finite_range hz)) y
private theorem isConstSpeedGeodesic_filtrationLift (y : Filtration2 𝔏) : isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.filtrationLift (ξ • y)) (norm2 y) := fun s t => by
  refine le_antisymm ((v.lipschitz_filtrationLift.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, smul_ray_constant_speed y s t]
  · have := abs_dist_sub_le (v.filtrationLift (s • y)) (v.filtrationLift (t • y)) IntegrableChain.o
    rwa [dist_filtrationLift_origin, dist_filtrationLift_origin, normOf_smul, normOf_smul, ← sub_mul, abs_mul, abs_of_nonneg (normOf_nonneg y),
      mul_comm] at this
private theorem centeredLift_smul (ξ : ℝ≥0) (y : Filtration2 𝔏) : v.centeredLift (ξ • y) = v.filtrationLift (ξ • y.centerByFirstMoment) := by rw [centeredLift,
    Filtration2.centerByFirstMoment_smul]
private theorem isConstSpeedGeodesic_centeredLift (y : Filtration2 𝔏) : isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.centeredLift (ξ • y)) (norm2 y.centerByFirstMoment) := by
  simp only [centeredLift_smul]
  exact v.isConstSpeedGeodesic_filtrationLift y.centerByFirstMoment
private theorem centeredLift_zero_smul (y : Filtration2 𝔏) : v.centeredLift ((0 : ℝ≥0) • y) =
    IntegrableChain.o := by rw [MetricCone.zero_smul2, centeredLift_zero]

theorem busemann_eq_integral (y : Filtration2 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.relativeVolume n = 0) :
    v.b y n = ∫ β, v.T.heightAt (v.placeImage (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.centerByFirstMoment.step).Finite := Filtration2.finite_range_shift hy _
  rw [b, rayPairing_eq_integral_heightIntegrand (P := v.pre) hy' (fun ξ => ?_) (v.isConstSpeedGeodesic_centeredLift y) (v.centeredLift_zero_smul y),
    ← integral_sub_right_eq_self (fun β => v.T.heightAt (v.placeImage (y.step β)) n.pt.1) (-y.firstMoment)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [heightIntegrand, show v.T.toMeasuredLattice.relativeVolume n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [centeredLift_smul]
    exact v.filtrationLift_isEnvelope (Filtration2.finite_range_smul hy' ξ)
theorem centeredLift_bounds (y y' : Filtration2 𝔏) : dist (v.centeredLift y) (v.centeredLift y') ≤ dist y.centerByFirstMoment y'.centerByFirstMoment ∧ v.relativeVolume (v.centeredLift y) = 0 ∧
    isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.centeredLift (ξ • y)) (norm2 y.centerByFirstMoment) ∧ v.centeredLift ((0 : ℝ≥0) • y) = IntegrableChain.o ∧
    ∀ n n', v.relativeVolume n = 0 → v.relativeVolume n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.centerByFirstMoment y'.centerByFirstMoment * dist n n' := by
  refine ⟨by simpa [centeredLift] using v.lipschitz_filtrationLift.dist_le_mul y.centerByFirstMoment y'.centerByFirstMoment, by rw [centeredLift, relativeVolume_filtrationLift,
      Filtration2.firstMoment_centerByFirstMoment v.mass_eq_one],
    v.isConstSpeedGeodesic_centeredLift y, v.centeredLift_zero_smul y, fun n n' _ _ => ?_⟩
  refine (v.isConstSpeedGeodesic_centeredLift y).abs_rayPairing_sub_sub_le (v.isConstSpeedGeodesic_centeredLift y') (fun t => ?_) n n'
  refine (v.lipschitz_filtrationLift.dist_le_mul _ _).trans_eq ?_
  rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, MetricCone.dist_smul_smul, NNReal.coe_one, one_mul, mul_comm]
theorem busemann_origin (y : Filtration2 𝔏) : v.b y IntegrableChain.o = 0 := by
  rw [← v.centeredLift_zero_smul y]
  exact rayPairing_basepoint fun ξ : ℝ≥0 => v.centeredLift (ξ • y)
theorem busemann_smul_shift (ξ : ℝ≥0) (c : ℝ) (y : Filtration2 𝔏) (n) : v.b ((ξ • y).translate2 c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.centeredLift (t • (ξ • y).translate2 c)) = fun t : ℝ≥0 => v.centeredLift ((t * ξ) • y) := funext fun t => by
    rw [v.centeredLift_smul t, v.centeredLift_smul (t * ξ), Filtration2.centerByFirstMoment_translate v.mass_eq_one, Filtration2.centerByFirstMoment_smul ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.isConstSpeedGeodesic_centeredLift y).rayPairing_reparametrize ξ n
theorem geodesicConcave_busemann (y : Filtration2 𝔏) : isGeodesicConcave (v.b y) := fun n n' t ht => by
  simp only [b]
  exact geodesicConcave_busemannSlope (v.isConstSpeedGeodesic_centeredLift y) n n' t ht
theorem abs_busemann_le (y : Filtration2 𝔏) (n) : |v.b y n| ≤ norm2 y.centerByFirstMoment * dist n IntegrableChain.o := by
  have := (v.isConstSpeedGeodesic_centeredLift y).abs_rayPairing_sub_le n IntegrableChain.o
  rwa [show busemannSlope (fun ξ : ℝ≥0 => v.centeredLift (ξ • y)) IntegrableChain.o = 0 from v.busemann_origin y, sub_zero] at this
theorem dist_centeredLift_origin (y : Filtration2 𝔏) : dist (v.centeredLift y) IntegrableChain.o = norm2 y.centerByFirstMoment := v.dist_filtrationLift_origin y.centerByFirstMoment
theorem zeroHeight_closed_convex : NonemptyClosedConvexSet {n ∈ v.B | v.relativeVolume n = 0} :=
  v.closed_convex_nonempty.inter2 (IntegrableChain.pointValue_levelSet_closed_convex ⟨IntegrableChain.o, v.height_origin⟩) ⟨v.centeredLift 0,
      v.centeredLift_mem_B 0, v.centeredLift_zero ▸ v.height_origin⟩
theorem inner_le_busemann (y z : Filtration2 𝔏) : pairing2 y.centerByFirstMoment z.centerByFirstMoment ≤ v.b y (v.centeredLift z) ∧ ∀ n, v.relativeVolume n = 0 →
    dist n (v.centeredLift y) ^ 2 ≤ dist n IntegrableChain.o ^ 2 + norm2 y.centerByFirstMoment ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← ray_functional_eq_inner]
    refine le_of_tendsto_of_tendsto' ((smul_ray_constant_speed y.centerByFirstMoment).tendsto_rayPairingApprox z.centerByFirstMoment)
        ((v.isConstSpeedGeodesic_centeredLift y).tendsto_rayPairingApprox (v.centeredLift z))
      fun t => ?_
    have short : dist (v.centeredLift z) (v.centeredLift (t • y)) ≤ dist z.centerByFirstMoment (t • y.centerByFirstMoment) :=
        Filtration2.centerByFirstMoment_smul t y ▸ (v.centeredLift_bounds z (t • y)).1
    rw [rayPairingApprox, rayPairingApprox, (smul_ray_constant_speed y.centerByFirstMoment).dist_zero_left2, (v.isConstSpeedGeodesic_centeredLift y).dist_zero_left2]
    gcongr
  · intro n _
    have := (v.isConstSpeedGeodesic_centeredLift y).dist_sq_at_one_le n
    rwa [one_smul, centeredLift_zero_smul] at this
theorem centeredLift_equivariant (g : v.T.toMeasuredLattice.X → v.T.toMeasuredLattice.X) (hg : Isometry g) (γ : Filtration2 𝔏 → Filtration2 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.centerByFirstMoment = (γ y).centerByFirstMoment)
    (h : ∀ y, (Set.range y.step).Finite → v.filtrationLift (γ y) = g (v.filtrationLift y)) (y : Filtration2 𝔏) (n) :
    v.centeredLift (γ y) = g (v.centeredLift y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hNuComm : ∀ z, v.centeredLift (γ z) = g (v.centeredLift z) := fun z => by
    rw [centeredLift, ← hc]
    exact eq_of_eq_on_finite_range (v.continuous_filtrationLift.comp hγ) (hg.continuous.comp v.continuous_filtrationLift) h z.centerByFirstMoment
  refine ⟨hNuComm y, ?_⟩
  simp only [b, ← hs, hNuComm]
  exact rayPairing_isometry hg _ n
end FiltrationPlace

end AuxiliaryTheory
