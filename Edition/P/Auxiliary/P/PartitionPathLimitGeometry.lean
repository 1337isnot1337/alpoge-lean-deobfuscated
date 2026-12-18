/- Reading edition
Builds a limit model J for a PointModel. For a compatible map F, lifted distances
converge, lift preserves dist and splits via ⊞₂, and disjoint add maps to ⊞₂.
-/

module

public import P.Auxiliary.L.LimitConstructionInterface
import P.Auxiliary.L.LiftLimitsForAdaptedPathModels

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace PointModel
variable (m : PointModel CoordSlot)
theorem exists_compatible_path_model : ∃ (J : Functional CoordSlot) (Δ : ℕ → Functional CoordSlot), m.tendstoFunctional J ∧ IsPartitionModel PartitionPath.IsFinitelyAdapted J Δ :=
  ⟨_, _, fun _ _ => (PathLiftLimits.integratedColumnDimension_lift_limit m).tendsto, PathLiftLimits.isPartitionModel_of_lift_limits m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def symmetricTowerExcess (f : Functional CoordSlot) (x x' : PartitionPath CoordSlot) (ϑ : ℝ) : ℝ :=
  (f (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (f (PathScheme.pairOfPaths x' x ϑ) - ϑ)

private theorem dist_add_sq_of_disjoint {I I' : Finset CoordSlot} {x y x' y' : PartitionPath CoordSlot} (hChainX : x.IsPosAdapted) (hChainY2 : y.IsPosAdapted)
    (hChainXPrime : x'.IsPosAdapted) (hChainYPrime : y'.IsPosAdapted) (hx : x.AdaptedTo I) (hy : y.AdaptedTo I) (hx' : x'.AdaptedTo I') (hy' : y'.AdaptedTo I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : PartitionPath CoordSlot} (hz : z.IsPosAdapted) => (m.rep.firstMoment_eq_zero_and_norm_eq admissible_chain_closure m.isModel hz).1
  rw [m.add I I' x x' hChainX hChainXPrime hx hx' hd, m.add I I' y y' hChainY2 hChainYPrime hy hy' hd]
  exact FiniteRankModel.Indep.dist_sum_sq_eq_add (m.prod.indep_of_disjoint hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) m.mass
    (fun a => .gen ⟨x, a, hChainX, hx, rfl⟩) (fun a => .gen ⟨x', a, hChainXPrime, hx', rfl⟩) (fun a => .gen ⟨y, a, hChainY2, hy, rfl⟩)
    (fun a => .gen ⟨y', a, hChainYPrime, hy', rfl⟩) ((mean hChainX).trans (mean hChainY2).symm)

private theorem lifted_tower_excess_mem_Icc {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} {liftMin ϱ : ℝ}
    (h : PathLiftLimits.HoldsAbove liftMin I fun b : Bool => if b then x' else x) (hLiftGe : liftMin ≤ ϱ) (ϑ : ℝ) :
    integratedColumnDimension m.F (PathScheme.pairOfPaths (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integratedColumnDimension m.F (PathScheme.pairOfPaths (x.lift liftMin I) (x'.lift liftMin I) ϑ) - ϑ) := by
  have low := m.isModel.functional_axioms.sum_weights_le_of_identity_columns _ (fun _ => true)
    (PathLiftLimits.isStandard_pair (h.chain ϱ hLiftGe false) (h.chain ϱ hLiftGe true) ϑ) fun _ _ => rfl
  have hPair := PathLiftLimits.antitoneOn_integratedColumnDimension_up m (s := PathScheme.pairOfPaths x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici hLiftGe hLiftGe
  simp only [PathLiftLimits.up_pair] at hPair
  exact ⟨sub_nonneg.2 (by simpa [PathScheme.pairOfPaths] using low), sub_le_sub_right hPair ϑ⟩

variable {m} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hTendstoJ : m.tendstoFunctional J) (h : IsPartitionModel PartitionPath.IsFinitelyAdapted J Δ)
  {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : FunctionalRep PartitionPath.IsFinitelyAdapted J M F)

include hTendstoJ in
private theorem tendstoFunctional.tendsto_lifted_tower_eval {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => integratedColumnDimension m.F (PathScheme.pairOfPaths (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (PathScheme.pairOfPaths x x' ϑ))) := by
  simpa only [PathLiftLimits.up_pair] using hTendstoJ _ I (PathLiftLimits.isStandard_pair ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (PathLiftLimits.on_pair hx hx' ϑ)

include hTendstoJ h r
theorem tendstoFunctional.tendsto_dist_lift {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨liftMin, start⟩ := PathLiftLimits.exists_holdsAbove (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : PathLiftLimits.HoldsAbove liftMin I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ hLiftGe => by
      rintro (_ | _)
      exacts [start.chain ϱ hLiftGe true, start.chain ϱ hLiftGe false]⟩
  have formula := fun ϱ hLiftGe =>
    m.rep.dist_sq_eq_two_mul_integral admissible_chain_closure m.isModel (start.chain ϱ hLiftGe false) (start.chain ϱ hLiftGe true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, symmetricTowerExcess (integratedColumnDimension m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, symmetricTowerExcess J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (symmetricTowerExcess (integratedColumnDimension m.F) (x.lift liftMin I) (x'.lift liftMin I))
      ((eventually_ge_atTop liftMin).mono fun ϱ hLiftGe => (formula ϱ hLiftGe).1.aestronglyMeasurable)
      ((eventually_ge_atTop liftMin).mono fun ϱ hLiftGe => .of_forall fun ϑ => ?_) (formula liftMin le_rfl).1
      (.of_forall fun ϑ => ((hTendstoJ.tendsto_lifted_tower_eval hx hx' ϑ).sub_const ϑ).add ((hTendstoJ.tendsto_lifted_tower_eval hx' hx ϑ).sub_const ϑ))
    have left := m.lifted_tower_excess_mem_Icc start hLiftGe ϑ
    have right := m.lifted_tower_excess_mem_Icc start' hLiftGe ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, symmetricTowerExcess J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.dist_sq_eq_two_mul_integral finite_support_chain_closure h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop liftMin).mono fun ϱ hLiftGe => ?_)
  exact (congrArg _ (formula ϱ hLiftGe).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem tendstoFunctional.dist_lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := hTendstoJ.tendsto_dist_lift h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.lift_lift, hx'.lift_lift] at lim
  exact tendsto_nhds_unique lim ((hTendstoJ.tendsto_dist_lift h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem tendstoFunctional.dist_sq_add_of_disjoint_in_limit {I I' : Finset CoordSlot} {x y x' y' : PartitionPath CoordSlot} (hx : x.AdaptedTo I) (hy : y.AdaptedTo I)
    (hx' : x'.AdaptedTo I') (hy' : y'.AdaptedTo I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((hTendstoJ.tendsto_dist_lift h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((hTendstoJ.tendsto_dist_lift h r hx hy).pow 2).add ((hTendstoJ.tendsto_dist_lift h r hx' hy').pow 2))
  filter_upwards [hx.eventually_admissible_lift, hy.eventually_admissible_lift, hx'.eventually_admissible_lift,
    hy'.eventually_admissible_lift, eventually_ge_atTop 0] with ϱ hChainX hChainY2 hChainXPrime hChainYPrime hRhoNonneg
  rw [PartitionPath.lift_add_of_disjoint hx hx' hd hRhoNonneg, PartitionPath.lift_add_of_disjoint hy hy' hd hRhoNonneg]
  exact m.dist_add_sq_of_disjoint hChainX hChainY2 hChainXPrime hChainYPrime (hx.lift hRhoNonneg) (hy.lift hRhoNonneg) (hx'.lift hRhoNonneg) (hy'.lift hRhoNonneg) hd

private theorem tendstoFunctional.dist_add_two_smul_of_disjoint {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := hTendstoJ.dist_sq_add_of_disjoint_in_limit h r hx (hx.rescaleTime (ξ := (2 : ℝ≥0)) (by norm_num)) hx' PartitionPath.supported_zero hd
  have hDistSqEq := hTendstoJ.dist_sq_add_of_disjoint_in_limit h r hx PartitionPath.supported_zero PartitionPath.supported_zero hx' hd
  have hDistTwiceEq : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using MetricCone.dist_scale 1 2 (F x)
  rw [PartitionPath.add_zero2, r.scale_eq_smul finite_support_chain_closure h ⟨I, hx⟩ two_ne_zero, hDistTwiceEq, r.zero] at double
  rw [PartitionPath.add_zero2, PartitionPath.add_comm', PartitionPath.add_zero2, r.zero, dist_comm 0] at hDistSqEq
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans hDistSqEq.symm)

theorem tendstoFunctional.add (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  eq_box_of_dist_double (hTendstoJ.dist_add_two_smul_of_disjoint h r hx hx' hd)
    (by rw [PartitionPath.add_comm', hTendstoJ.dist_add_two_smul_of_disjoint h r hx' hx hd.symm, dist_comm])

omit hTendstoJ in
private theorem inner_eq_quantileInner_of_comparable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hc : PartitionPath.ComparableOn I x x') :
    pairing2 (F x) (F x') = PartitionPath.quantileInner I x x' := by
  rw [pairing2, (r.firstMoment_eq_zero_and_norm_eq finite_support_chain_closure h ⟨I, hc.1⟩).2, (r.firstMoment_eq_zero_and_norm_eq finite_support_chain_closure h ⟨I, hc.2.1⟩).2,
    r.dist_eq_quantileDist finite_support_chain_closure h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1, hc.1.norm_sq_eq_pairing, hc.2.1.norm_sq_eq_pairing]
  ring

theorem tendstoFunctional.lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x : PartitionPath CoordSlot) (hx : x.AdaptedTo I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (agreeOn I))) ⊞₂ F x := by
  have top : (PartitionPath.F (agreeOn I)).AdaptedTo I := PartitionPath.supported_F le_rfl
  have up : (x.lift ϱ I).AdaptedTo I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : PartitionPath CoordSlot}, z.AdaptedTo I → norm2 (F z) ^ 2 = PartitionPath.quantileInner I z z := fun hz => by
    rw [(r.firstMoment_eq_zero_and_norm_eq finite_support_chain_closure h ⟨I, hz⟩).2, hz.norm_sq_eq_pairing]
  have up_top := inner_eq_quantileInner_of_comparable h r (hx.compatible_lifts_and_steps ϱ.coe_nonneg le_rfl).2.1
  have hCompatFst := inner_eq_quantileInner_of_comparable h r (hx.compatible_lifts_and_steps ϱ.coe_nonneg le_rfl).1
  have hCompatSnd := inner_eq_quantileInner_of_comparable h r (hx.compatible_lifts_and_steps le_rfl le_rfl).2.1
  rw [hx.lift_zero] at hCompatFst hCompatSnd
  have expand := fun {z : PartitionPath CoordSlot} (hz : z.AdaptedTo I) => PartitionPath.pairing_lift_left hx hz ϱ.coe_nonneg
  have self : norm2 (F (x.lift ϱ I)) ^ 2 =
      pairing2 (F (x.lift ϱ I)) (ϱ • F (PartitionPath.F (agreeOn I))) + pairing2 (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, inner_smul_right2, up_top, hCompatFst, PartitionPath.pairing_comm I _ (x.lift ϱ I),
      PartitionPath.pairing_comm I x]
  have box : norm2 (ϱ • F (PartitionPath.F (agreeOn I)) ⊞₂ F x) ^ 2 = norm2 (F (x.lift ϱ I)) ^ 2 := by
    rw [self, normOf_box_sq, normOf_smul, mul_pow, sq top, sq hx, inner_smul_left2, inner_smul_right2, inner_comm _ (F x), hCompatSnd, up_top,
      hCompatFst, expand top, expand hx, PartitionPath.pairing_comm I x (PartitionPath.F _)]
    ring
  exact eq_add_of_norm_le ((sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 box).ge (box.trans self).le
end PointModel

end AuxiliaryTheory
