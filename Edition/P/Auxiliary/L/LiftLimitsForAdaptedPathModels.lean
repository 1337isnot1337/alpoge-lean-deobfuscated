/- Reading edition
For a PointModel, proves lifted column dimensions are eventually antitone and bounded,
giving atTop and 𝒰 ≤ atTop ultrafilter lift limits that satisfy IsPartitionModel.
-/

module

public import P.Auxiliary.S.SupportIndependentPathLiftLimits

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PathLiftLimits
open PartitionPath MetricCone

variable {N : Type} [SizedIndex N] [DecidableEq N] (m : PointModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : PathScheme N ρ κ}

theorem integratedColumnDimension_up_le (hs : s.IsStandard PartitionPath.IsPosAdapted) (on : s.AllPathsAdaptedTo I) (η : ℝ≥0) :
    integratedColumnDimension m.F (up η I s) ≤ integratedColumnDimension m.F s := by
  have mean := (m.rep.firstMoment_eq_zero_and_norm_eq admissible_chain_closure m.isModel (admissible_F (I := I) le_rfl)).1
  have hProfileLe := antitone_profileIntegral_scaled_add m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [MetricCone.zero_smul2, zero_box, ← fun i => m.map_lift_eq_box (hs.1 i) (on i)] at hProfileLe
  rwa [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]

structure HoldsAbove (threshold : ℝ) (I : Finset N) {κ : Type} (x : κ → PartitionPath N) : Prop where
  nonneg : 0 ≤ threshold
  on : ∀ i, (x i).AdaptedTo I
  chain : ∀ ϱ, threshold ≤ ϱ → ∀ i, ((x i).lift ϱ I).IsPosAdapted

theorem exists_holdsAbove {κ : Type} [Finite κ] {x : κ → PartitionPath N} (on : ∀ i, (x i).AdaptedTo I) : ∃ threshold,
    HoldsAbove threshold I x :=
  let ⟨threshold, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).eventually_admissible_lift))
  ⟨threshold, (h threshold le_rfl).1, on, fun ϱ hThresholdLe => (h ϱ hThresholdLe).2⟩

theorem antitoneOn_integratedColumnDimension_up {threshold : ℝ} (h : HoldsAbove threshold I s.x) (hStdBasis : HasStandardBasisColumns s.v) :
    AntitoneOn (fun ϱ => integratedColumnDimension m.F (up ϱ I s)) (Set.Ici threshold) := fun ϱ hThresholdLe σ _ le => by
  have hDimUpLe := integratedColumnDimension_up_le m (s := up ϱ I s) ⟨h.chain ϱ hThresholdLe, hStdBasis⟩ (fun i =>
      (h.on i).lift (h.nonneg.trans hThresholdLe))
    (σ - ϱ).toNNReal
  simpa only [PathScheme.mapPaths, fun i => (h.on i).lift_lift, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using hDimUpLe

variable {m} {f : Functional N}

theorem exists_bounds_up_of_admissibleFunctionalBelow (hf : AdmissibleFunctionalBelow PartitionPath.IsPosAdapted
    (integratedColumnDimension m.F) f) {threshold : ℝ} (h : HoldsAbove threshold I s.x) (hStdBasis :
    HasStandardBasisColumns s.v) :
    ∃ a b, ∀ ϱ, threshold ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id hStdBasis
  refine ⟨∑ j, s.β (c j), integratedColumnDimension m.F (up threshold I s), fun ϱ hThresholdLe => ?_⟩
  have valid : (up ϱ I s).IsStandard PartitionPath.IsPosAdapted := ⟨h.chain ϱ hThresholdLe, hStdBasis⟩
  exact ⟨hf.functional_axioms.sum_weights_le_of_identity_columns _ c valid hc,
    (hf.le _ valid).trans (antitoneOn_integratedColumnDimension_up m h hStdBasis Set.self_mem_Ici hThresholdLe hThresholdLe)⟩

theorem integratedColumnDimension_lift_limit (m : PointModel N) : IsLiftLimit atTop (integratedColumnDimension m.F)
    (liftLimit atTop (integratedColumnDimension m.F)) := by
  refine isLiftLimit_of_exists_tendsto le_rfl m.isModel.functional_axioms fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨threshold, h⟩ := exists_holdsAbove on
  obtain ⟨a, b, bounds2⟩ := exists_bounds_up_of_admissibleFunctionalBelow m.isModel.dominates_self h hs.2
  have anti : Antitone fun ϱ => integratedColumnDimension m.F (up (max ϱ threshold) I s) := fun ϱ σ le =>
    antitoneOn_integratedColumnDimension_up m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (bounds2 _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop threshold] with ϱ hThresholdLe
    rw [max_eq_left hThresholdLe]

theorem ultrafilter_limit_of_admissibleFunctionalBelow (hf : AdmissibleFunctionalBelow PartitionPath.IsPosAdapted
    (integratedColumnDimension m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IsLiftLimit 𝒰 f (liftLimit 𝒰 f) := by
  refine isLiftLimit_of_exists_tendsto h𝒰 hf.functional_axioms fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨threshold, h⟩ := exists_holdsAbove on
  obtain ⟨a, b, bounds2⟩ := exists_bounds_up_of_admissibleFunctionalBelow hf h hs.2
  exact ⟨_, tendsto_ultrafilterLimit_of_bounded 𝒰 (h𝒰 ((eventually_ge_atTop threshold).mono fun ϱ hThresholdLe =>
    abs_le_max_abs_abs (bounds2 ϱ hThresholdLe).1 (bounds2 ϱ hThresholdLe).2))⟩

namespace IsLiftLimit
variable {J J' : Functional N} {Δ : ℕ → Functional N} (lim : IsLiftLimit atTop J J') (h : IsPartitionModel PartitionPath.IsPosAdapted J Δ)
include lim h

theorem map_rescaleTime {ξ : ℝ} (hξ : 0 < ξ) (hs : s.IsStandard IsFinitelyAdapted) : J' (s.rescaleTime ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := exists_on hs
  have hScaledTendsto := (lim.tendsto (s := s.rescaleTime ξ) ⟨fun i => finite_support_chain_closure.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).rescaleTime hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (hScaledTendsto.congr' ((eventually_standard_up hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, PathScheme.rescaleTime, PathScheme.mapPaths, scale_lift hξ]

theorem convexOn_weights (hs : s.IsStandard IsFinitelyAdapted) : ConvexOn ℝ Set.univ fun β => J' (s.withShifts β) := by
  obtain ⟨I, on⟩ := exists_on hs
  have hTendstoByBeta := fun β => lim.tendsto (s := s.withShifts β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (hTendstoByBeta _) (((hTendstoByBeta β).const_smul a).add ((hTendstoByBeta β').const_smul b))
    ((eventually_standard_up hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem map_pairOfPaths {x x' : PartitionPath N} (hc : ComparableOn I x x') (ϑ : ℝ) :
    J' (PathScheme.pairOfPaths x x' ϑ) = ϑ + gaussianHinge (quantileDist I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (isStandard_pair ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (on_pair hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.eventually_admissible_lift, hc.2.1.eventually_admissible_lift, eventually_ge_atTop 0] with ϱ ch ch' hRhoNonneg
  rw [up_pair, h.pair I _ _ ϑ ch ch' (hc.lift hRhoNonneg).1, (hc.lift hRhoNonneg).2]
end IsLiftLimit

theorem isPartitionModel_of_lift_limits (m : PointModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IsPartitionModel IsFinitelyAdapted (liftLimit atTop (integratedColumnDimension m.F)) fun ℓ => liftLimit 𝒰 (m.Δ ℓ) :=
  have lim := integratedColumnDimension_lift_limit m
  have hDimensionLimit : IsLiftLimit 𝒰 (integratedColumnDimension m.F) (liftLimit atTop (integratedColumnDimension m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { functional_axioms := lim.functional_axioms_of_lift_limit le_rfl m.isModel.functional_axioms
    primeDefects := hDimensionLimit.primeDefects_of_lift_limit h𝒰 m.primeDefects fun _ hℓ =>
        ultrafilter_limit_of_admissibleFunctionalBelow (m.isModel.dominates_at_prime hℓ) h𝒰
    unit := fun _ i q hq => lim.scaleColumn le_rfl fun s => m.isModel.unit s i q hq
    scale := fun _ _ hξ hs => lim.map_rescaleTime m.isModel hξ hs
    convex := fun _ hs => lim.convexOn_weights m.isModel hs
    pair := fun _ _ _ ϑ _ _ hc => lim.map_pairOfPaths m.isModel hc ϑ }

end AuxiliaryTheory.PathLiftLimits
