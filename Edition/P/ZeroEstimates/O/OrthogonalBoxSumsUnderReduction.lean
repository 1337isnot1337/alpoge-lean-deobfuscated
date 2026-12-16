/- Reading edition
Uses disjoint support to obtain Gram orthogonality and proves that reduction preserves box
sums of centered filtrations with independent scaled partition elements.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.D.DenseEquivariantModelPredicates
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.B.BoxSumGrowthAndDegreeBounds
public import P.PrimeCoordinates.S.SwapSymmetricSequencesAndTheirCenters
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.I.IndependenceAndDeterminacy
public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

theorem finite_fields_boxSum_eq_cone_boxSum {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u : ℕ → X) :
    ∀ N, PrimeCoordinates.boxSum u N = MetricCone.boxSum u N
  | 0 => rfl
  | N + 1 => by rw [PrimeCoordinates.boxSum, MetricCone.boxSum, finite_fields_boxSum_eq_cone_boxSum u N]

theorem gram_path_eq_zero_of_disjoint {A : ArithmeticModel} {I I' : Finset CoordSlot} {y : A.M.F} {x : PartitionPath CoordSlot}
    (hy : SupportedOn I y) (hx : x.AdaptedTo I') (hxp : x.IsFinitelyAdapted) (hd : Disjoint I I') : pairing2 y (A.F x) = 0 := by
  rw [inner_comm]
  exact gram_eq_zero_of_disjoint_support (W := A.toEquivariantModel) hd.symm (polar_of_adapted_path hxp) (supported_on_of_adapted hx) hy

theorem gram_res_path_reduce_nonpos {A : ArithmeticModel} (P : Nat.Primes) {I I' : Finset CoordSlot} {y : A.M.F} {x : PartitionPath CoordSlot}
    (hy : SupportedOn I y) (hx : x.AdaptedTo I') (hxp : x.IsFinitelyAdapted) (hd : Disjoint I I') :
    pairing2 ((A.res P).F x) (A.restrictValue P y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := exists_disjoint_support_swaps hd ∅
  have hfix : ∀ i, σ i • A.restrictValue P y = A.restrictValue P y := by
    intro i
    rw [← reduce_smul_action]
    congr 1
    refine hy (σ i) (I' ∪ J i) (isInvolutiveSwap.renaming (hc.swap_action i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.remove_basic_tensor i)).symm
  have hip : ∀ i, pairing2 (σ i • (A.res P).F x) (A.restrictValue P y) = pairing2 ((A.res P).F x) (A.restrictValue P y) := by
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
  refine nonpos_of_nat_mul_le_sqrt (D := norm2 ((A.res P).F x) * norm2 (A.restrictValue P y)) fun N hN => ?_
  have hsum := sum_inner_le_partial_box_sum_inner (fun i => σ i • (A.res P).F x) N (A.restrictValue P y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [partial_box_sum_eq_box_sum] at hsum
  have hn := norm_box_sum_swaps_le (X := (A.res P).M.F) hc' (polar_of_adapted_path (W := A.res P) hxp)
    (supported_on_of_adapted (W := A.res P) hx) hN
  calc (N : ℝ) * pairing2 ((A.res P).F x) (A.restrictValue P y)
      ≤ pairing2 (MetricCone.boxSum (fun i => σ i • (A.res P).F x) N) (A.restrictValue P y) := hsum
    _ ≤ norm2 (MetricCone.boxSum (fun i => σ i • (A.res P).F x) N) * norm2 (A.restrictValue P y) := (le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)
    _ ≤ norm2 ((A.res P).F x) * √N * norm2 (A.restrictValue P y) := by
      rw [← finite_fields_boxSum_eq_cone_boxSum]
      exact mul_le_mul_of_nonneg_right hn (by unfold norm2; exact dist_nonneg)
    _ = norm2 ((A.res P).F x) * norm2 (A.restrictValue P y) * √N := by ring

theorem reduce_boxSum_of_gram_eq_zero {A : ArithmeticModel} (P : Nat.Primes) {y z : A.M.F} (h0 : pairing2 y z = 0)
    (h1 : pairing2 (A.restrictValue P y) (A.restrictValue P z) = 0) : A.restrictValue P (y ⊞₂ z) = A.restrictValue P y ⊞₂ A.restrictValue P z := by
  have hdist : dist (A.restrictValue P y) (A.restrictValue P z) = dist y z := by
    have h2 : dist (A.restrictValue P y) (A.restrictValue P z) ^ 2 = dist y z ^ 2 := by
      rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  exact map_box_of_dist_eq (ArithmeticModel.lipschitz_reduce P) (ArithmeticModel.reduce_smul P) hdist

theorem gram_zero_and_reduce_boxSum_path {A : ArithmeticModel} (P : Nat.Primes) {I I' : Finset CoordSlot} {y : A.M.F} {x : PartitionPath CoordSlot}
    (hy : SupportedOn I y) (hc : y.mean2 = 0) (hx : x.AdaptedTo I') (hxp : x.IsFinitelyAdapted) (hd : Disjoint I I') :
    pairing2 (A.restrictValue P y) ((A.res P).F x) = 0 ∧ A.restrictValue P (y ⊞₂ A.F x) = A.restrictValue P y ⊞₂ (A.res P).F x := by
  have h0 : pairing2 y (A.F x) = 0 := gram_path_eq_zero_of_disjoint hy hx hxp hd
  have hip : pairing2 (A.restrictValue P y) ((A.res P).F x) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [inner_comm]
      exact gram_res_path_reduce_nonpos P hy hx hxp hd
    · have := ArithmeticModel.inner_le_inner_reduce P y (A.F x)
      rwa [h0, ArithmeticModel.reduce_F_of_admissible P hxp] at this
  refine ⟨hip, ?_⟩
  rw [reduce_boxSum_of_gram_eq_zero P h0 (by rwa [ArithmeticModel.reduce_F_of_admissible P hxp]), ArithmeticModel.reduce_F_of_admissible P hxp]

theorem reduceFiltration_boxAdd_of_indep {A : ArithmeticModel} (P : Nat.Primes) {Γ Δ : Type} {X : SampleDomain → Γ} {W : SampleDomain → Δ} {y : A.M.F}
    (hy : Invariant2 X y) (hc : y.mean2 = 0) (hind : Indep X W) (hW : Loc W) (c : ℝ≥0) :
    A.restrictValue P (y ⊞₂ c • partitionValue A.toEquivariantModel W) = A.restrictValue P y ⊞₂ c • partitionValue (A.res P) W := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := EquivariantIndependence.exists_injective_variable_code hind
  have hLoc : Loc (rename2 g W) := ⟨I', hW'⟩
  have hon : (PartitionPath.F (Setoid.ker (rename2 g W))).AdaptedTo I' := PartitionPath.supported_F (PrimeCoordinates.dependsOn_iff_kerOn.1 hW')
  have hOn : (PartitionPath.F (Setoid.ker (rename2 g W))).IsFinitelyAdapted := partitionPath_isAdapted hLoc
  have hIndep : SupportedOn I (g • y) := by
    intro h I'' hRename hdisj
    have hConjFix : rename2 (g⁻¹ * h * g) X = X := by
      rw [RenamingInvariance.rename_mul, RenamingInvariance.rename_mul, PrimeCoordinates.Renaming.rename_eq_of_disjoint hRename hdisj.symm hX,
        RenamingInvariance.rename_inv_rename]
    have := hy (g⁻¹ * h * g) hConjFix
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hMeanZero : (g • y).mean2 = 0 := by rw [EquivariantModel.smul_eq_actOn, EquivariantModel.degree_actOn, hc]
  obtain ⟨h0, -⟩ := gram_zero_and_reduce_boxSum_path P hIndep hMeanZero hon hOn hd
  have hq : pairing2 (g • y) (A.F (PartitionPath.F (Setoid.ker (rename2 g W)))) = 0 := gram_path_eq_zero_of_disjoint hIndep hon hOn hd
  have key : A.restrictValue P (g • y ⊞₂ c • partitionValue A.toEquivariantModel (rename2 g W)) =
      A.restrictValue P (g • y) ⊞₂ c • partitionValue (A.res P) (rename2 g W) := by
    have hResEq : A.restrictValue P (c • partitionValue A.toEquivariantModel (rename2 g W)) = c • partitionValue (A.res P) (rename2 g W) := by
      rw [ArithmeticModel.reduce_smul, reduce_partitionElement P hLoc]
    rw [reduce_boxSum_of_gram_eq_zero P ?_ ?_, hResEq]
    · simp only [partitionValue, inner_smul_right2]
      rw [hq, mul_zero]
    · rw [hResEq]
      simp only [partitionValue, inner_smul_right2]
      rw [h0, mul_zero]
  have hGeneral : ∀ {K : Type} [Field K] (V : EquivariantModel K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ c • partitionValue V (rename2 g W)) = u ⊞₂ c • partitionValue V W := by
    intro K _ V u
    rw [← smul_partitionElement g hW, EquivariantModel.smul_eq_actOn V g⁻¹, EquivariantModel.actOn_add, EquivariantModel.actOn_smul]
    simp only [← EquivariantModel.smul_eq_actOn, inv_smul_smul]
  rw [← hGeneral A.toEquivariantModel y, reduce_smul_action, key, reduce_smul_action, hGeneral (A.res P)]

end ZeroEstimates
