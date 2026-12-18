/- Reading edition
Shows that a limiting functional on pair-indexed partition paths admits a model, using
midpoint characterisations in CAT(0) cones and Pythagorean additivity of distances across
disjoint index sets.
-/

module
public import P.Auxiliary.L.LimitConstructionInterfacePart2
import P.Auxiliary.L.LiftLimitIntegratedDimension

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
theorem exists_compatible_imported_model : ∃ (J : Functional CoordSlot) (Δ : ℕ → Functional CoordSlot), m.tendstoFunctional J ∧ IsPartitionModel PartitionPath.IsFinitelyAdapted J Δ := by
  refine ⟨_, _, ?_, SchemeLimit.importedIsModel_of_lift_limits m (Ultrafilter.of_le (atTop : Filter ℝ))⟩
  exact fun _ _ hs on => (SchemeLimit.integratedColumnDimension_lift_limit m).tendsto hs on

private theorem eq_cone_sum_of_norm_and_gram {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {w a b : X}
    (hn : norm2 w ^ 2 = norm2 (a ⊞₂ b) ^ 2) (hi : pairing2 w a + pairing2 w b = norm2 (a ⊞₂ b) ^ 2) : w = a ⊞₂ b :=
  eq_add_of_norm_le ((pow_le_pow_iff_left₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 hn.le) hi.ge

private theorem integrated_column_dim_sub_mem_icc_of_le {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} {scale6 ϱ : ℝ} (h0 : 0 ≤ scale6)
    (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I) (hc : ∀ ϱ, scale6 ≤ ϱ → (x.lift ϱ I).IsPosAdapted ∧ (x'.lift ϱ I).IsPosAdapted)
    (hGammaLe10 : scale6 ≤ ϱ) (ϑ : ℝ) :
    integratedColumnDimension m.F (PathScheme.pairOfPaths (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integratedColumnDimension m.F (PathScheme.pairOfPaths (x.lift scale6 I) (x'.lift scale6 I) ϑ) - ϑ) := by
  have hf : SchemeLimit.HoldsAbove scale6 I (PathScheme.pairOfPaths x x' ϑ).x :=
    ⟨h0, fun b => by cases b <;> simpa [PathScheme.pairOfPaths],
      fun t ht b => by cases b <;> simp [PathScheme.pairOfPaths, hc t ht]⟩
  have hPairVSpec : HasStandardBasisColumns (PathScheme.pairOfPaths x x' ϑ).v := fun _ => ⟨true, fun _ => by simp [PathScheme.pairOfPaths]⟩
  have le := SchemeLimit.antitoneOn_integratedColumnDimension_up m hf hPairVSpec (Set.mem_Ici.2 le_rfl) hGammaLe10 hGammaLe10
  simp only [SchemeLimit.up_pair] at le
  refine ⟨?_, by linarith⟩
  rw [m.rep.tower_value_eq_hinge chainClosure_importedChain m.transform_limit_bound (hc ϱ hGammaLe10).1 (hc ϱ hGammaLe10).2, add_sub_cancel_left]
  exact integral_nonneg fun _ => le_max_right _ _

private theorem dist_sq_add_of_disjoint_chains {I I' : Finset CoordSlot} {x y x' y' : PartitionPath CoordSlot} (hcLe2 : x.IsPosAdapted) (hChainY2 : y.IsPosAdapted)
    (hXImported : x'.IsPosAdapted) (hYPrime2 : y'.IsPosAdapted) (hx : x.AdaptedTo I) (hy : y.AdaptedTo I) (hx' : x'.AdaptedTo I') (hy' : y'.AdaptedTo I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have w : ∀ {z : PartitionPath CoordSlot} {K : Finset CoordSlot}, z.IsPosAdapted → z.AdaptedTo K →
      ∀ a, (m.F z).step a ∈ {S | SubmoduleModel.Generated (supportedSteps PartitionPath.IsPosAdapted m.F K) Unit S} :=
    fun c o a => SubmoduleModel.Generated.gen ⟨_, a, c, o, rfl⟩
  have mean : ∀ {z : PartitionPath CoordSlot}, z.IsPosAdapted → (m.F z).mean2 = 0 :=
    fun c => (m.rep.state_comparison_of_same_subset chainClosure_importedChain m.transform_limit_bound c).1
  rw [m.add I I' x x' hcLe2 hXImported hx hx' hd, m.add I I' y y' hChainY2 hYPrime2 hy hy' hd]
  exact FiniteRankModel.Indep.dist_sum_sq_eq_add (m.prod.linear_independent_of_cover hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) m.mass
    (w hcLe2 hx) (w hXImported hx')
    (w hChainY2 hy) (w hYPrime2 hy') ((mean hcLe2).trans (mean hChainY2).symm)

variable {m} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hIndexJ : m.tendstoFunctional J) (h : IsPartitionModel PartitionPath.IsFinitelyAdapted J Δ)
  {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : DegreeCompatible PartitionPath.IsFinitelyAdapted J M F)

include hIndexJ h r
theorem tendstoFunctional.tendsto_dist_ultraproduct {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨scale6, hAboveRho⟩ := eventually_atTop.1
    ((hx.eventually_admissible_lift.and hx'.eventually_admissible_lift).and (eventually_ge_atTop (0 : ℝ)))
  have hc : ∀ ϱ, scale6 ≤ ϱ → (x.lift ϱ I).IsPosAdapted ∧ (x'.lift ϱ I).IsPosAdapted := fun ϱ hGammaLe10 => (hAboveRho ϱ hGammaLe10).1
  have h0 : 0 ≤ scale6 := (hAboveRho scale6 le_rfl).2
  have hDistSqAboveRho := fun ϱ (hGammaLe10 : scale6 ≤ ϱ) =>
    m.rep.dist_sq_eq_norm_sq_sub_inner chainClosure_importedChain m.transform_limit_bound (hc ϱ hGammaLe10).1 (hc ϱ hGammaLe10).2
  have lim : ∀ {y y' : PartitionPath CoordSlot}, y.AdaptedTo I → y'.AdaptedTo I → ∀ ϑ : ℝ,
      Tendsto (fun ϱ : ℝ => integratedColumnDimension m.F (PathScheme.pairOfPaths (y.lift ϱ I) (y'.lift ϱ I) ϑ)) atTop
        (𝓝 (J (PathScheme.pairOfPaths y y' ϑ))) :=
    fun hy hy' ϑ => (hIndexJ (PathScheme.pairOfPaths _ _ ϑ) I (SchemeLimit.isStandard_pair ⟨I, hy⟩ ⟨I, hy'⟩ ϑ)
      (SchemeLimit.on_pair hy hy' ϑ)).congr fun ϱ => by rw [← SchemeLimit.up_pair]
  have hsq : Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I)) ^ 2) atTop
      (𝓝 (dist (F x) (F x') ^ 2)) := by
    have hint : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0,
        (integratedColumnDimension m.F (PathScheme.pairOfPaths (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ +
          (integratedColumnDimension m.F (PathScheme.pairOfPaths (x'.lift ϱ I) (x.lift ϱ I) ϑ) - ϑ))) atTop
        (𝓝 (∫ ϑ in Set.Ioi 0, (J (PathScheme.pairOfPaths x x' ϑ) - ϑ + (J (PathScheme.pairOfPaths x' x ϑ) - ϑ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hDistSqAboveRho scale6 le_rfl).1 ?_
      · filter_upwards [eventually_ge_atTop scale6] with ϱ hGammaLe10 using (hDistSqAboveRho ϱ hGammaLe10).1.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop scale6] with ϱ hGammaLe10
        refine Eventually.of_forall fun ϑ => ?_
        have a := integrated_column_dim_sub_mem_icc_of_le m h0 hx hx' hc hGammaLe10 ϑ
        have b := integrated_column_dim_sub_mem_icc_of_le m h0 hx' hx (fun t ht => (hc t ht).symm) hGammaLe10 ϑ
        rw [Real.norm_of_nonneg (by linarith [a.1, b.1])]
        linarith [a.2, b.2]
      · exact Eventually.of_forall fun ϑ =>
          ((lim hx hx' ϑ).sub_const ϑ).add ((lim hx' hx ϑ).sub_const ϑ)
    rw [(r.dist_sq_eq_norm_sq_sub_inner chainClosure_reachable h ⟨I, hx⟩ ⟨I, hx'⟩).2]
    refine (hint.const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop scale6] with ϱ hGammaLe10 using (hDistSqAboveRho ϱ hGammaLe10).2.symm
  simpa only [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem tendstoFunctional.dist_lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have shift := (hIndexJ.tendsto_dist_ultraproduct h r hx hx').comp
    (tendsto_atTop_add_const_left atTop (ϱ : ℝ) tendsto_id)
  refine tendsto_nhds_unique (hIndexJ.tendsto_dist_ultraproduct h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)) ?_
  exact shift.congr fun t => by simp only [Function.comp, id, hx.lift_lift, hx'.lift_lift]

omit hIndexJ in
private theorem inner_eq_quantileInner_of_comparable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (hc : PartitionPath.ComparableOn I x x') :
    pairing2 (F x) (F x') = PartitionPath.quantileInner I x x' := by
  have n : ∀ {z : PartitionPath CoordSlot}, z.AdaptedTo I → norm2 (F z) ^ 2 = PartitionPath.quantileInner I z z := fun hz => by
    rw [(r.state_comparison_of_same_subset chainClosure_reachable h ⟨I, hz⟩).2, hz.norm_sq_eq_pairing]
  have e := dist_sq_eq_norm_sq_sub_inner (F x) (F x')
  rw [n hc.1, n hc.2.1, r.dist_eq_quantileDist chainClosure_reachable h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc,
    PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1] at e
  linarith

private theorem tendstoFunctional.dist_add_sq_of_disjoint {I I' : Finset CoordSlot} {x y x' y' : PartitionPath CoordSlot} (hx : x.AdaptedTo I)
    (hy : y.AdaptedTo I) (hx' : x'.AdaptedTo I') (hy' : y'.AdaptedTo I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique
    (((hIndexJ.tendsto_dist_ultraproduct h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((hIndexJ.tendsto_dist_ultraproduct h r hx hy).pow 2).add ((hIndexJ.tendsto_dist_ultraproduct h r hx' hy').pow 2))
  filter_upwards [eventually_ge_atTop 0, hx.eventually_admissible_lift, hy.eventually_admissible_lift,
    hx'.eventually_admissible_lift, hy'.eventually_admissible_lift] with ϱ h0 c c' d d'
  rw [PartitionPath.lift_add_of_disjoint hx hx' hd h0, PartitionPath.lift_add_of_disjoint hy hy' hd h0]
  exact dist_sq_add_of_disjoint_chains m c c' d d' (hx.lift h0) (hy.lift h0) (hx'.lift h0) (hy'.lift h0) hd

theorem tendstoFunctional.add (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' := by
  have z : (PartitionPath.zeroPath : PartitionPath CoordSlot).AdaptedTo I := PartitionPath.topPath_adapted
  have z' : (PartitionPath.zeroPath : PartitionPath CoordSlot).AdaptedTo I' := PartitionPath.topPath_adapted
  have sq := fun {y y' : PartitionPath CoordSlot} (hy : y.AdaptedTo I) (hy' : y'.AdaptedTo I') =>
    hIndexJ.dist_add_sq_of_disjoint h r hx hy hx' hy' hd
  have d0 := sq z z'
  have d1 := sq hx z'
  have d2 := sq z hx'
  have d3 := hIndexJ.dist_add_sq_of_disjoint h r hx z z' hx' hd
  have hZeroAddXPrime : PartitionPath.zeroPath.add x' = x' := by rw [PartitionPath.add_comm', PartitionPath.add_zero2]
  simp only [PartitionPath.add_zero2, hZeroAddXPrime, r.zero, dist_self, ← norm2.eq_1, dist_comm (0 : M.F)] at d0 d1 d2 d3
  have e1 := dist_sq_eq_norm_sq_sub_inner (F (x.add x')) (F x)
  have e2 := dist_sq_eq_norm_sq_sub_inner (F (x.add x')) (F x')
  have hDistSqImages := dist_sq_eq_norm_sq_sub_inner (F x) (F x')
  refine eq_cone_sum_of_norm_and_gram ?_ ?_ <;> rw [normOf_box_sq] <;> linarith

theorem tendstoFunctional.lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x : PartitionPath CoordSlot) (hx : x.AdaptedTo I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (agreeOn I))) ⊞₂ F x := by
  have hL : (x.lift ϱ I).AdaptedTo I := hx.lift ϱ.coe_nonneg
  have hLiftStepCompat := hx.compatible_lifts_and_steps ϱ.coe_nonneg ϱ.coe_nonneg
  have c0 := hx.compatible_lifts_and_steps ϱ.coe_nonneg le_rfl
  have c1 := hx.compatible_lifts_and_steps le_rfl le_rfl
  rw [hx.lift_zero] at c0 c1
  have hT : (PartitionPath.F (agreeOn I)).AdaptedTo I := hLiftStepCompat.2.1.2.1
  have n : ∀ {z : PartitionPath CoordSlot}, z.AdaptedTo I → norm2 (F z) ^ 2 = PartitionPath.quantileInner I z z := fun hz => by
    rw [(r.state_comparison_of_same_subset chainClosure_reachable h ⟨I, hz⟩).2, hz.norm_sq_eq_pairing]
  have n1 := n hL
  have hNormT := n hT
  have hNormX := n hx
  have hInnerStepEq := inner_eq_quantileInner_of_comparable h r hLiftStepCompat.2.1
  have hInnerLiftEq := inner_eq_quantileInner_of_comparable h r c0.1
  have hInnerStepSymmEq := inner_eq_quantileInner_of_comparable h r c1.2.1.symm
  have l1 := PartitionPath.pairing_lift_left hx hL ϱ.coe_nonneg
  have hLiftPairingT := PartitionPath.pairing_lift_left hx hT ϱ.coe_nonneg
  have hLiftPairingX := PartitionPath.pairing_lift_left hx hx ϱ.coe_nonneg
  have hPairingCommFLift := PartitionPath.pairing_comm I (PartitionPath.F (agreeOn I)) (x.lift ϱ I)
  have hPairingCommXLift := PartitionPath.pairing_comm I x (x.lift ϱ I)
  have hPairingCommXF := PartitionPath.pairing_comm I x (PartitionPath.F (agreeOn I))
  refine eq_cone_sum_of_norm_and_gram ?_ ?_ <;>
    rw [normOf_box_sq, normOf_smul, inner_smul_left2] <;> try rw [inner_smul_right2]
  · linear_combination n1 + l1 + (ϱ : ℝ) * hPairingCommFLift + hPairingCommXLift + (ϱ : ℝ) * hLiftPairingT + hLiftPairingX + (ϱ : ℝ) * hPairingCommXF
      - (ϱ : ℝ) ^ 2 * hNormT - hNormX - 2 * (ϱ : ℝ) * hInnerStepSymmEq
  · linear_combination (ϱ : ℝ) * hInnerStepEq + hInnerLiftEq + (ϱ : ℝ) * hLiftPairingT + hLiftPairingX + (ϱ : ℝ) * hPairingCommXF
      - (ϱ : ℝ) ^ 2 * hNormT - hNormX - 2 * (ϱ : ℝ) * hInnerStepSymmEq
end PointModel

end AuxiliaryTheory
