/- Reading edition
Uses limits of lifted partition paths to establish distance preservation under lifting,
additivity on disjoint supports, and an inner product formula for comparable paths.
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
theorem exists_compatible_imported_model : ∃ (J : Functional CoordSlot) (Δ : ℕ → Functional CoordSlot), m.tendstoFunctional J ∧ importedIsModel PartitionPath.IsAdapted2 J Δ :=
  ⟨_, _, fun _ _ => (PathLiftLimits.integratedColumnDimension_lift_limit m).tendsto, PathLiftLimits.importedIsModel_of_lift_limits m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def symmetricTowerExcess (f : Functional CoordSlot) (x x' : PartitionPath CoordSlot) (ϑ : ℝ) : ℝ :=
  (f (Scheme2.pair2 x x' ϑ) - ϑ) + (f (Scheme2.pair2 x' x ϑ) - ϑ)

private theorem dist_add_sq_of_disjoint {I I' : Finset CoordSlot} {x y x' y' : PartitionPath CoordSlot} (hcLe2 : x.ImportedChain) (hChainY2 : y.ImportedChain)
    (hChainXPrime : x'.ImportedChain) (hChainYPrime : y'.ImportedChain) (hx : x.Adapted2 I) (hy : y.Adapted2 I) (hx' : x'.Adapted2 I') (hy' : y'.Adapted2 I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : PartitionPath CoordSlot} (hz : z.ImportedChain) => (m.rep.state_comparison_of_same_subset admissible_chain_closure m.isModelIff hz).1
  rw [m.add I I' x x' hcLe2 hChainXPrime hx hx' hd, m.add I I' y y' hChainY2 hChainYPrime hy hy' hd]
  exact FiniteRankModel.Indep.dist_sum_sq_eq_add (m.prod.linear_independent_of_cover hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) m.mass
    (fun a => .gen ⟨x, a, hcLe2, hx, rfl⟩) (fun a => .gen ⟨x', a, hChainXPrime, hx', rfl⟩) (fun a => .gen ⟨y, a, hChainY2, hy, rfl⟩)
    (fun a => .gen ⟨y', a, hChainYPrime, hy', rfl⟩) ((mean hcLe2).trans (mean hChainY2).symm)

private theorem lifted_tower_excess_mem_Icc {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} {scale6 ϱ : ℝ}
    (h : PathLiftLimits.HoldsAbove scale6 I fun b : Bool => if b then x' else x) (hGammaLe10 : scale6 ≤ ϱ) (ϑ : ℝ) :
    integratedColumnDimension m.F (Scheme2.pair2 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integratedColumnDimension m.F (Scheme2.pair2 (x.lift scale6 I) (x'.lift scale6 I) ϑ) - ϑ) := by
  have low := m.isModelIff.additionLawsExistIff.sum_weights_le_of_identity_columns _ (fun _ => true)
    (PathLiftLimits.isStandard_pair (h.chain ϱ hGammaLe10 false) (h.chain ϱ hGammaLe10 true) ϑ) fun _ _ => rfl
  have hPair := PathLiftLimits.antitoneOn_integratedColumnDimension_up m (s := Scheme2.pair2 x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici hGammaLe10 hGammaLe10
  simp only [PathLiftLimits.up_pair] at hPair
  exact ⟨sub_nonneg.2 (by simpa [Scheme2.pair2] using low), sub_le_sub_right hPair ϑ⟩

variable {m} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hIndexJ : m.tendstoFunctional J) (h : importedIsModel PartitionPath.IsAdapted2 J Δ)
  {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : DegreeCompatible PartitionPath.IsAdapted2 J M F)

include hIndexJ in
private theorem tendstoFunctional.tendsto_lifted_tower_eval {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hx : x.Adapted2 I) (hx' : x'.Adapted2 I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => integratedColumnDimension m.F (Scheme2.pair2 (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (Scheme2.pair2 x x' ϑ))) := by
  simpa only [PathLiftLimits.up_pair] using hIndexJ _ I (PathLiftLimits.isStandard_pair ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (PathLiftLimits.on_pair hx hx' ϑ)

include hIndexJ h r
theorem tendstoFunctional.tendsto_dist_ultraproduct {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hx : x.Adapted2 I) (hx' : x'.Adapted2 I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨scale6, start⟩ := PathLiftLimits.exists_holdsAbove (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : PathLiftLimits.HoldsAbove scale6 I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ hGammaLe10 => by
      rintro (_ | _)
      exacts [start.chain ϱ hGammaLe10 true, start.chain ϱ hGammaLe10 false]⟩
  have formula := fun ϱ hGammaLe10 =>
    m.rep.dist_sq_eq_norm_sq_sub_inner admissible_chain_closure m.isModelIff (start.chain ϱ hGammaLe10 false) (start.chain ϱ hGammaLe10 true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, symmetricTowerExcess (integratedColumnDimension m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, symmetricTowerExcess J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (symmetricTowerExcess (integratedColumnDimension m.F) (x.lift scale6 I) (x'.lift scale6 I))
      ((eventually_ge_atTop scale6).mono fun ϱ hGammaLe10 => (formula ϱ hGammaLe10).1.aestronglyMeasurable)
      ((eventually_ge_atTop scale6).mono fun ϱ hGammaLe10 => .of_forall fun ϑ => ?_) (formula scale6 le_rfl).1
      (.of_forall fun ϑ => ((hIndexJ.tendsto_lifted_tower_eval hx hx' ϑ).sub_const ϑ).add ((hIndexJ.tendsto_lifted_tower_eval hx' hx ϑ).sub_const ϑ))
    have left := m.lifted_tower_excess_mem_Icc start hGammaLe10 ϑ
    have right := m.lifted_tower_excess_mem_Icc start' hGammaLe10 ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, symmetricTowerExcess J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.dist_sq_eq_norm_sq_sub_inner finite_support_chain_closure h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop scale6).mono fun ϱ hGammaLe10 => ?_)
  exact (congrArg _ (formula ϱ hGammaLe10).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem tendstoFunctional.dist_lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.Adapted2 I) (hx' : x'.Adapted2 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := hIndexJ.tendsto_dist_ultraproduct h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.lift_lift, hx'.lift_lift] at lim
  exact tendsto_nhds_unique lim ((hIndexJ.tendsto_dist_ultraproduct h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem tendstoFunctional.dist_sq_add_of_disjoint_in_limit {I I' : Finset CoordSlot} {x y x' y' : PartitionPath CoordSlot} (hx : x.Adapted2 I) (hy : y.Adapted2 I)
    (hx' : x'.Adapted2 I') (hy' : y'.Adapted2 I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((hIndexJ.tendsto_dist_ultraproduct h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((hIndexJ.tendsto_dist_ultraproduct h r hx hy).pow 2).add ((hIndexJ.tendsto_dist_ultraproduct h r hx' hy').pow 2))
  filter_upwards [hx.eventually_admissible_lift, hy.eventually_admissible_lift, hx'.eventually_admissible_lift,
    hy'.eventually_admissible_lift, eventually_ge_atTop 0] with ϱ hcLe2 hChainY2 hChainXPrime hChainYPrime hGammaLe10
  rw [PartitionPath.lift_add_of_disjoint hx hx' hd hGammaLe10, PartitionPath.lift_add_of_disjoint hy hy' hd hGammaLe10]
  exact m.dist_add_sq_of_disjoint hcLe2 hChainY2 hChainXPrime hChainYPrime (hx.lift hGammaLe10) (hy.lift hGammaLe10) (hx'.lift hGammaLe10) (hy'.lift hGammaLe10) hd

private theorem tendstoFunctional.dist_add_two_smul_of_disjoint {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hx : x.Adapted2 I) (hx' : x'.Adapted2 I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := hIndexJ.dist_sq_add_of_disjoint_in_limit h r hx (hx.scale_transfer_props (ξ := (2 : ℝ≥0)) (by norm_num)) hx' PartitionPath.supported_zero hd
  have hPathBound := hIndexJ.dist_sq_add_of_disjoint_in_limit h r hx PartitionPath.supported_zero PartitionPath.supported_zero hx' hd
  have hDistTwiceEq : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using MetricCone.dist_scale 1 2 (F x)
  rw [PartitionPath.add_zero2, r.scale_eq_smul finite_support_chain_closure h ⟨I, hx⟩ two_ne_zero, hDistTwiceEq, r.zero] at double
  rw [PartitionPath.add_zero2, PartitionPath.add_comm', PartitionPath.add_zero2, r.zero, dist_comm 0] at hPathBound
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans hPathBound.symm)

theorem tendstoFunctional.add (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.Adapted2 I) (hx' : x'.Adapted2 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  eq_box_of_dist_double (hIndexJ.dist_add_two_smul_of_disjoint h r hx hx' hd)
    (by rw [PartitionPath.add_comm', hIndexJ.dist_add_two_smul_of_disjoint h r hx' hx hd.symm, dist_comm])

omit hIndexJ in
private theorem inner_eq_quantileInner_of_comparable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hc : PartitionPath.Comparable3 I x x') :
    pairing2 (F x) (F x') = PartitionPath.quantileInner I x x' := by
  rw [pairing2, (r.state_comparison_of_same_subset finite_support_chain_closure h ⟨I, hc.1⟩).2, (r.state_comparison_of_same_subset finite_support_chain_closure h ⟨I, hc.2.1⟩).2,
    r.dist_eq_quantileDist finite_support_chain_closure h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1, hc.1.norm_sq_eq_pairing, hc.2.1.norm_sq_eq_pairing]
  ring

theorem tendstoFunctional.lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x : PartitionPath CoordSlot) (hx : x.Adapted2 I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (agreeOn I))) ⊞₂ F x := by
  have top : (PartitionPath.F (agreeOn I)).Adapted2 I := PartitionPath.supported_F le_rfl
  have up : (x.lift ϱ I).Adapted2 I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : PartitionPath CoordSlot}, z.Adapted2 I → norm2 (F z) ^ 2 = PartitionPath.quantileInner I z z := fun hz => by
    rw [(r.state_comparison_of_same_subset finite_support_chain_closure h ⟨I, hz⟩).2, hz.norm_sq_eq_pairing]
  have up_top := inner_eq_quantileInner_of_comparable h r (hx.compatible_lifts_and_steps ϱ.coe_nonneg le_rfl).2.1
  have hCompatFst := inner_eq_quantileInner_of_comparable h r (hx.compatible_lifts_and_steps ϱ.coe_nonneg le_rfl).1
  have hCompatSnd := inner_eq_quantileInner_of_comparable h r (hx.compatible_lifts_and_steps le_rfl le_rfl).2.1
  rw [hx.lift_zero] at hCompatFst hCompatSnd
  have expand := fun {z : PartitionPath CoordSlot} (hz : z.Adapted2 I) => PartitionPath.pairing_lift_left hx hz ϱ.coe_nonneg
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
