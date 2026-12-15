/- Reading edition
Shows that integrated column dimension is monotone under lifting and eventually antitone,
then combines these bounds to obtain lift limits, scaling, convexity, and pair formulas,
and imported model properties along ultrafilters.
-/

module
public import P.Auxiliary.P.PathLiftLimitsAndSupports

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.SchemeLimit
open PartitionPath MetricCone

variable {N : Type} [SizedIndex N] [DecidableEq N] (m : PointModel N) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {I : Finset N} {s : Scheme2 N ρ κ}

theorem integratedColumnDimension_up_le (hs : s.IsStandard PartitionPath.ImportedChain) (on : s.On2 I) (η : ℝ≥0) :
    integratedColumnDimension m.F (up η I s) ≤ integratedColumnDimension m.F s := by
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]
  simp only [up, Scheme2.mapPaths, fun i => m.map_lift_eq_box (hs.1 i) (on i) η]
  refine (profileIntegral_add_left_le m.mass hs.2 _ _ _).trans_eq ?_
  simp [Filtration2.degree_smul, (m.rep.state_comparison_of_same_subset chainClosure_importedChain m.transform_limit_bound (admissible_F (I := I) le_rfl)).1]

structure HoldsAbove (scale6 : ℝ) (I : Finset N) {κ : Type} (x : κ → PartitionPath N) : Prop where
  nonneg : 0 ≤ scale6
  on : ∀ i, (x i).Adapted2 I
  chain : ∀ ϱ, scale6 ≤ ϱ → ∀ i, ((x i).lift ϱ I).ImportedChain

theorem exists_holdsAbove {κ : Type} [Finite κ] {x : κ → PartitionPath N} (on : ∀ i, (x i).Adapted2 I) :
    ∃ scale6, HoldsAbove scale6 I x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_all.2 fun i => (on i).eventually_admissible_lift)
  exact ⟨max a 0, le_max_right _ _, on, fun ϱ hGammaLe10 => ha ϱ ((le_max_left _ _).trans hGammaLe10)⟩

theorem antitoneOn_integratedColumnDimension_up {scale6 : ℝ} (h : HoldsAbove scale6 I s.x) (hWitness : HasStandardBasisColumns s.v) :
    AntitoneOn (fun ϱ => integratedColumnDimension m.F (up ϱ I s)) (Set.Ici scale6) := by
  intro a ha b _ hab
  have hb : up b I s = up (b - a).toNNReal I (up a I s) := by
    simp only [up, Scheme2.mapPaths, (h.on _).lift_lift, Real.coe_toNNReal _ (sub_nonneg.2 hab),
      add_sub_cancel]
  simp only [hb]
  exact integratedColumnDimension_up_le m (s := up a I s) ⟨h.chain a ha, hWitness⟩
    (fun i => (h.on i).lift (h.nonneg.trans ha)) _

variable {m} {f : Functional N}

theorem exists_bounds_up_of_nestedPowerBound (hf : NestedPowerBound PartitionPath.ImportedChain (integratedColumnDimension m.F) f) {scale6 : ℝ} (h : HoldsAbove scale6 I s.x)
    (hWitness : HasStandardBasisColumns s.v) :
    ∃ a b, ∀ ϱ, scale6 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using hWitness
  refine ⟨∑ j, s.β (c j), integratedColumnDimension m.F (up scale6 I s), fun ϱ hGammaLe10 => ?_⟩
  have hUpChainWitness : (up ϱ I s).IsStandard PartitionPath.ImportedChain := ⟨h.chain ϱ hGammaLe10, fun j => ⟨c j, hc j⟩⟩
  exact ⟨hf.additionLawsExistIff.sum_upper_bound _ c hUpChainWitness hc, (hf.le _ hUpChainWitness).trans
    (antitoneOn_integratedColumnDimension_up m h (fun j => ⟨c j, hc j⟩) le_rfl hGammaLe10 hGammaLe10)⟩

theorem integratedColumnDimension_lift_limit (m : PointModel N) :
    IsLiftLimit atTop (integratedColumnDimension m.F) (liftLimit atTop (integratedColumnDimension m.F)) := by
  refine is_lift_limit_of_exists_tendsto le_rfl m.transform_limit_bound.additionLawsExistIff fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨scale6, h⟩ := exists_holdsAbove (I := I) on
  obtain ⟨a, _, hab⟩ := exists_bounds_up_of_nestedPowerBound m.transform_limit_bound.nestedBound_self h hs.2
  let g := fun ϱ => integratedColumnDimension m.F (up (max ϱ scale6) I s)
  refine ⟨_, (tendsto_atTop_ciInf (f := g) (fun a b hab' => antitoneOn_integratedColumnDimension_up m h hs.2
    (le_max_right _ _) (le_max_right _ _) (max_le_max hab' le_rfl))
    ⟨a, Set.forall_mem_range.2 fun _ => (hab _ (le_max_right _ _)).1⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop scale6] with ϱ hGammaLe10
  simp [g, max_eq_left hGammaLe10]

theorem ultrafilter_limit_of_nestedPowerBound (hf : NestedPowerBound PartitionPath.ImportedChain (integratedColumnDimension m.F) f) {𝒰 : Ultrafilter ℝ}
    (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IsLiftLimit 𝒰 f (liftLimit 𝒰 f) := by
  refine is_lift_limit_of_exists_tendsto h𝒰 hf.additionLawsExistIff fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨scale6, h⟩ := exists_holdsAbove (I := I) on
  obtain ⟨a, b, hab⟩ := exists_bounds_up_of_nestedPowerBound hf h hs.2
  exact (isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun ϱ => f (up ϱ I s))
    (le_principal_iff.2 (((eventually_ge_atTop scale6).filter_mono h𝒰).mono hab))).imp
    fun _ => And.right

namespace IsLiftLimit
variable {J J' : Functional N} {Δ : ℕ → Functional N} (lim : IsLiftLimit atTop J J')
  (h : importedIsModel PartitionPath.ImportedChain J Δ)
include lim h

theorem scale_transfer_props {ξ : ℝ} (hξ : 0 < ξ) (hs : s.IsStandard IsAdapted2) : J' (s.scale_transfer_props ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := exists_on hs
  have hs' : (s.scale_transfer_props ξ).IsStandard IsAdapted2 := ⟨fun i => chainClosure_reachable.scale (hs.1 i) hξ, hs.2⟩
  have e : ∀ ϱ, up (ξ * ϱ) I (s.scale_transfer_props ξ) = (up ϱ I s).scale_transfer_props ξ := fun ϱ => by
    simp only [up, Scheme2.mapPaths, Scheme2.scale_transfer_props, scale_lift hξ]
  refine tendsto_nhds_unique ((lim.tendsto hs' fun i => (on i).scale_transfer_props hξ).comp
    (tendsto_id.const_mul_atTop hξ)) (((lim.tendsto hs on).const_mul ξ).congr' ?_)
  filter_upwards [eventually_standard_up hs on] with ϱ hWitness
  simp only [Function.comp_apply, id, e, h.scale _ _ hξ hWitness]

theorem convexOn_weights (hs : s.IsStandard IsAdapted2) : ConvexOn ℝ Set.univ fun β => J' (s.withShifts β) := by
  obtain ⟨I, on⟩ := exists_on hs
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  have t := fun β => lim.tendsto (s := s.withShifts β) hs on
  refine le_of_tendsto_of_tendsto (t _) (((t β).const_mul a).add ((t β').const_mul b)) ?_
  filter_upwards [eventually_standard_up hs on] with ϱ hWitness
  exact (h.convex (up ϱ I s) hWitness).2 trivial trivial ha hb hab

theorem pair2 {x x' : PartitionPath N} (hc : Comparable3 I x x') (ϑ : ℝ) :
    J' (Scheme2.pair2 x x' ϑ) = ϑ + gaussianHinge (quantileDist I x x') ϑ := by
  have t := lim.tendsto (isStandard_pair ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (on_pair hc.1 hc.2.1 ϑ)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [hc.1.eventually_admissible_lift, hc.2.1.eventually_admissible_lift, eventually_ge_atTop 0]
    with ϱ h1 h2 h0
  have hl := hc.lift h0
  rw [up_pair, h.pair I _ _ ϑ h1 h2 hl.1, hl.2]
end IsLiftLimit

theorem importedIsModel_of_lift_limits (m : PointModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    importedIsModel IsAdapted2 (liftLimit atTop (integratedColumnDimension m.F)) fun ℓ => liftLimit 𝒰 (m.Δ ℓ) :=
  have lim := integratedColumnDimension_lift_limit m
  { additionLawsExistIff := lim.additionLawsExistIff le_rfl m.transform_limit_bound.additionLawsExistIff
    transfer_prime_family_laws := (⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩ : IsLiftLimit 𝒰 _ _).transfer_prime_family_laws h𝒰 m.transfer_prime_family_laws
      fun _ hℓ => ultrafilter_limit_of_nestedPowerBound (m.transform_limit_bound.nestedBound_at_prime hℓ) h𝒰
    unit := fun _ i q hq => lim.scaleColumn le_rfl fun t => m.transform_limit_bound.unit t i q hq
    scale := fun _ _ => lim.scale_transfer_props m.transform_limit_bound
    convex := fun _ => lim.convexOn_weights m.transform_limit_bound
    pair := fun _ _ _ ϑ _ _ hc => lim.pair2 m.transform_limit_bound hc ϑ }

end AuxiliaryTheory.SchemeLimit
