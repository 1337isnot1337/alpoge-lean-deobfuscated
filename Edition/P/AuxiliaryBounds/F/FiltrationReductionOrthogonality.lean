/- Reading edition
Proves equivariance of filtration reduction, establishes Gram bounds for disjoint
supports, and shows when reduction preserves binary sums involving independent partitions.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.O.OrthogonalBoxSumsUnderReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.PositionwiseLiftCorrection
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduceFiltration_smul_renaming (w : Setup2 L) (p : Place2 L) (g : RenamingGroup) (y : w.W.M.F) :
    w.restrictValue p (g • y) = g • w.restrictValue p y := by
  rw [EquivariantModel.smul_eq_actOn w.W, EquivariantModel.smul_eq_actOn (w.A.res p.1.P)]
  exact LocalExpansionData.reduce_action w.toLocalExpansionData p g y

theorem gram_eq_zero_of_disjoint_adapted (w : Setup2 L) {I I' : Finset CoordSlot} {y : w.W.M.F} {x : PartitionPath CoordSlot}
    (hy : SupportedOn I y) (hx : x.AdaptedTo I') (hxp : x.IsFinitelyAdapted) (hd : Disjoint I I') : pairing2 y (w.W.F x) = 0 := by
  haveI := w.toExt.isDense
  rw [inner_comm]
  exact gram_eq_zero_of_disjoint_support (W := w.W) hd.symm (polar_of_adapted_path hxp) (supported_on_of_adapted hx) hy

theorem gram_reduce_le_zero_of_disjoint (w : Setup2 L) (p : Place2 L) {I I' : Finset CoordSlot} {y : w.W.M.F} {x : PartitionPath CoordSlot}
    (hy : SupportedOn I y) (hx : x.AdaptedTo I') (hxp : x.IsFinitelyAdapted) (hd : Disjoint I I') :
    pairing2 ((w.A.res p.1.P).F x) (w.restrictValue p y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := exists_disjoint_support_swaps hd ∅
  have hfix : ∀ i, σ i • w.restrictValue p y = w.restrictValue p y := by
    intro i
    rw [← reduceFiltration_smul_renaming w p]
    congr 1
    refine hy (σ i) (I' ∪ J i) (isInvolutiveSwap.renaming (hc.swap_action i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.remove_basic_tensor i)).symm
  have hip : ∀ i, pairing2 (σ i • (w.A.res p.1.P).F x) (w.restrictValue p y) = pairing2 ((w.A.res p.1.P).F x) (w.restrictValue p y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [EquivariantModel.smul_eq_actOn, EquivariantModel.inner_actOn]
  have hc' : DisjointSupportSwaps ∅ I' σ J :=
    { disjoint2 := Finset.disjoint_empty_left _
      swap_action := hc.swap_action
      remove_basic_tensor := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.remove_basic_tensor k)
      hDisjoint7 := hc.hDisjoint7 }
  refine nonpos_of_nat_mul_le_sqrt (D := norm2 ((w.A.res p.1.P).F x) * norm2 (w.restrictValue p y)) fun N hN => ?_
  have hsum := sum_inner_le_partial_box_sum_inner (fun i => σ i • (w.A.res p.1.P).F x) N (w.restrictValue p y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [partial_box_sum_eq_box_sum] at hsum
  have hn := norm_box_sum_swaps_le (X := (w.A.res p.1.P).M.F) hc' (polar_of_adapted_path (W := w.A.res p.1.P) hxp)
    (supported_on_of_adapted (W := w.A.res p.1.P) hx) hN
  calc (N : ℝ) * pairing2 ((w.A.res p.1.P).F x) (w.restrictValue p y)
      ≤ pairing2 (MetricCone.boxSum (fun i => σ i • (w.A.res p.1.P).F x) N) (w.restrictValue p y) := hsum
    _ ≤ norm2 (MetricCone.boxSum (fun i => σ i • (w.A.res p.1.P).F x) N) * norm2 (w.restrictValue p y) :=
        (le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)
    _ ≤ norm2 ((w.A.res p.1.P).F x) * √N * norm2 (w.restrictValue p y) := by
      rw [← finite_fields_boxSum_eq_cone_boxSum]
      exact mul_le_mul_of_nonneg_right hn (by unfold norm2; exact dist_nonneg)
    _ = norm2 ((w.A.res p.1.P).F x) * norm2 (w.restrictValue p y) * √N := by ring

theorem reduceFiltration_boxAdd_of_gram_zero (w : Setup2 L) (p : Place2 L) {y z : w.W.M.F} (h0 : pairing2 y z = 0)
    (h1 : pairing2 (w.restrictValue p y) (w.restrictValue p z) = 0) : w.restrictValue p (y ⊞₂ z) = w.restrictValue p y ⊞₂ w.restrictValue p z := by
  have hdist : dist (w.restrictValue p y) (w.restrictValue p z) = dist y z := by
    have h2 : dist (w.restrictValue p y) (w.restrictValue p z) ^ 2 = dist y z ^ 2 := by
      rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, (LocalExpansionData.degree_reduce w.toLocalExpansionData p y).2, (LocalExpansionData.degree_reduce w.toLocalExpansionData p z).2, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  have hlip : LipschitzWith 1 (w.restrictValue p) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using LocalExpansionData.lipschitz_reduce w.toLocalExpansionData p a b
  exact map_box_of_dist_eq hlip (fun a u => (w.res p).reduce_smul a u) hdist

theorem reduceFiltration_boxAdd_of_indep (w : Setup2 L) (p : Place2 L) {Γ Δ : Type} {shiftedX : SampleDomain → Γ} {Z : SampleDomain → Δ} {y : w.W.M.F}
    (hy : PrimeCoordinates.Invariant2 shiftedX y) (hc : y.mean2 = 0) (hind : Indep shiftedX Z) (hDataZ : Loc Z) :
    w.restrictValue p (y ⊞₂ partitionValue w.W Z) = w.restrictValue p y ⊞₂ partitionValue (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := EquivariantIndependence.exists_injective_variable_code hind
  have locW : Loc (rename2 g Z) := ⟨I', hW'⟩
  have hon : (PartitionPath.F (Setoid.ker (rename2 g Z))).AdaptedTo I' := PartitionPath.supported_F (PrimeCoordinates.dependsOn_iff_kerOn.1 hW')
  have hPartProp : (PartitionPath.F (Setoid.ker (rename2 g Z))).IsFinitelyAdapted := partitionPath_isAdapted locW
  have hIndep : SupportedOn I (g • y) := by
    intro h I'' hI hdisj
    have hFixShift : rename2 (g⁻¹ * h * g) shiftedX = shiftedX := by
      rw [RenamingInvariance.rename_mul, RenamingInvariance.rename_mul, PrimeCoordinates.Renaming.rename_eq_of_disjoint hI hdisj.symm hX,
        RenamingInvariance.rename_inv_rename]
    have := hy (g⁻¹ * h * g) hFixShift
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hq : pairing2 (g • y) (w.W.F (PartitionPath.F (Setoid.ker (rename2 g Z)))) = 0 := gram_eq_zero_of_disjoint_adapted w hIndep hon hPartProp hd
  have h0 : pairing2 (w.restrictValue p (g • y)) ((w.A.res p.1.P).F (PartitionPath.F (Setoid.ker (rename2 g Z)))) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [inner_comm]
      exact gram_reduce_le_zero_of_disjoint w p hIndep hon hPartProp hd
    · have := (w.res p).inner_le_inner_reduce (g • y) (w.W.F (PartitionPath.F (Setoid.ker (rename2 g Z))))
      change pairing2 _ _ ≤ pairing2 (w.restrictValue p _) (w.restrictValue p _) at this
      rwa [hq, LocalExpansionData.reduce_filtration_of_adapted w.toLocalExpansionData p _ hPartProp] at this
  have hResEq : w.restrictValue p (partitionValue w.W (rename2 g Z)) = partitionValue (w.A.res p.1.P) (rename2 g Z) := reduce_partitionElement w.toLocalExpansionData p locW
  have key : w.restrictValue p (g • y ⊞₂ partitionValue w.W (rename2 g Z)) = w.restrictValue p (g • y) ⊞₂ partitionValue (w.A.res p.1.P) (rename2 g Z) := by
    rw [reduceFiltration_boxAdd_of_gram_zero w p ?_ ?_, hResEq]
    · simpa only [partitionValue] using hq
    · rw [hResEq]
      simpa only [partitionValue] using h0
  have hGeneral : ∀ {K : Type} [Field K] (V : EquivariantModel K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ partitionValue V (rename2 g Z)) = u ⊞₂ partitionValue V Z := by
    intro K _ V u
    rw [← smul_partitionElement g hDataZ, EquivariantModel.smul_eq_actOn V g⁻¹, EquivariantModel.actOn_add]
    simp only [← EquivariantModel.smul_eq_actOn, inv_smul_smul]
  rw [← hGeneral w.W y, reduceFiltration_smul_renaming w p, key, reduceFiltration_smul_renaming w p, hGeneral (w.A.res p.1.P)]

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.PositionwiseLiftCorrection
