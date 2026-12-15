/- Reading edition
Splits multi cones at a threshold θ into truncated and excess parts, using translation
contraction and cancellation over disjoint index blocks, and bounds the distance of the
resulting decomposition.
-/

module
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
import P.AuxiliaryBounds.L.LayeredSumThresholdSplitting
import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.I.IndexedPartitionElementLocality
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.AuxiliaryBounds.N.NondegeneratePairToolkit
import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds
import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (hDensity4 : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem isDecreasingProfile_min_const {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (θ : ℝ≥0) : IsDecreasingProfile n fun i μ => min (a i μ) θ := by
  refine ⟨fun m => (ha.1 m).min measurable_const, ⟨θ, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right θ (ha.2.2.1 m μ), fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem isDecreasingProfile_tsub {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (θ : ℝ≥0) : IsDecreasingProfile n fun i μ => a i μ - θ := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => (ha.1 m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (ha.2.2.1 m μ) θ, fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem dist_add_right_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_box_eq_of_compatible x y x' y

theorem partition_index_compat_of_disjoint {J J' : Finset CoordSlot} (hd : Disjoint J J') {z : W.M.F} (hz : SupportedOn J' z) :
    Filtration2.CancelsOnSteps (partitionValue W (restrictTo J)) (indexElement W J) z := by
  have htop : SupportedOn J (partitionValue W (restrictTo J)) := Invariant2.supported_on_of_depends_on (partitionElement_fixedByStabilizer (Locality.loc_restrict J)) (Locality.restrict_dependsOn J)
  have hneg : InFixedPolar (indexElement W J) := polar_of_adapted_path (negStep_top_adapted J)
  refine ((partition_index_opposite J).compatible_iff_inner_add_eq_zero z).2 ?_
  rw [inner_comm z, inner_comm z, gram_eq_zero_of_disjoint_support hd (polar_partitionElement (Locality.loc_restrict J)) htop hz, gram_eq_zero_of_disjoint_support hd hneg (SupportedStabilizerProjections.supported_index_element J) hz]
  simp

theorem add_cancel_disjoint_blocks {I I' : Finset CoordSlot} (hd : Disjoint I I') {x y : W.M.F} (hx : SupportedOn I x)
    (hy : SupportedOn I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • partitionValue W (restrictTo I)) ⊞₂ (y ⊞₂ θ • partitionValue W (restrictTo I'))) ⊞₂ T • indexElement W I) ⊞₂ θ • indexElement W I' = x ⊞₂ y := by
  have hRestrictPartitionSupported : SupportedOn I' (partitionValue W (restrictTo I')) := Invariant2.supported_on_of_depends_on (partitionElement_fixedByStabilizer (Locality.loc_restrict I')) (Locality.restrict_dependsOn I')
  have hu : SupportedOn I' (y ⊞₂ θ • partitionValue W (restrictTo I')) :=
    (supported_on_closed_subcone I').1.box _ hy _ ((supported_on_closed_subcone I').1.smul θ _ hRestrictPartitionSupported)
  have ho := (partition_index_opposite (W := W) I).smul T
  have ho' := (partition_index_opposite (W := W) I').smul θ
  have hTCancelsAtX : Filtration2.CancelsOnSteps (T • partitionValue W (restrictTo I)) (T • indexElement W I) x := (partition_index_opposite I).compatible_smul_pair (SupportedOn.eval_pairing_cancels hx) T
  have hTCancelsAtShift : Filtration2.CancelsOnSteps (T • partitionValue W (restrictTo I)) (T • indexElement W I) (y ⊞₂ θ • partitionValue W (restrictTo I')) :=
    (partition_index_opposite I).compatible_smul_pair (partition_index_compat_of_disjoint hd hu) T
  have hThetaCancelsAtX : Filtration2.CancelsOnSteps (θ • partitionValue W (restrictTo I')) (θ • indexElement W I') x :=
    (partition_index_opposite I').compatible_smul_pair (partition_index_compat_of_disjoint hd.symm hx) θ
  have ky' : Filtration2.CancelsOnSteps (θ • partitionValue W (restrictTo I')) (θ • indexElement W I') y := (partition_index_opposite I').compatible_smul_pair (SupportedOn.eval_pairing_cancels hy) θ
  have h1 : (x ⊞₂ T • partitionValue W (restrictTo I)) ⊞₂ (y ⊞₂ θ • partitionValue W (restrictTo I')) =
      (x ⊞₂ (y ⊞₂ θ • partitionValue W (restrictTo I'))) ⊞₂ T • partitionValue W (restrictTo I) := by
    rw [box_comm (x ⊞₂ _) _, ← ho.box_add_assoc hTCancelsAtShift hTCancelsAtX, box_comm _ x]
  rw [h1, ho.box_opposite_cancel (ho.compatible_box hTCancelsAtX hTCancelsAtShift), ← ho'.box_add_assoc hThetaCancelsAtX ky', ho'.box_opposite_cancel (ho'.compatible_box hThetaCancelsAtX ky')]


theorem cone_split_at_threshold {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, A α 0 μ ≤ T) {Θ targetType : Type} [Fintype Θ] [Fintype targetType]
    {F F' : SampleDomain → σ → ZMod (p ^ n)} {Q : SampleDomain → Θ} {Q' : SampleDomain → targetType} (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q'))) :
    (Cone.coneSum2 hDensity4 n A (fun o => F o + F' o) ⊞₂ θ • partitionValue W (pair2 F' Q')) ⊞₂ T • partitionValue W (pair2 F Q) =
      (Cone.coneSum2 hDensity4 n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • partitionValue W (pair2 F Q)) ⊞₂
        (Cone.coneSum2 hDensity4 n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • partitionValue W (pair2 F' Q')) := by
  have hFQNondeg : Uniform2 (pair2 F Q) := hU.of_pair_left
  have hOtherFQNondeg : Uniform2 (pair2 F' Q') := hU.snd
  have hF : Uniform2 F := hFQNondeg.of_pair_left
  have hF' : Uniform2 F' := hOtherFQNondeg.of_pair_left
  have hQ : Uniform2 Q := hFQNondeg.snd
  have hQ' : Uniform2 Q' := hOtherFQNondeg.snd
  have hP : Uniform2 (pair2 (pair2 F F') (pair2 Q Q')) := by
    have := Locality.nondegenerate_comp_equiv hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have hFFPairNondeg : Uniform2 (pair2 F F') := hP.of_pair_left
  have hQIndepTriple : Indep Q (pair2 (pair2 F F') Q') := by
    have := Locality.nondegenerate_comp_equiv hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Uniform2.linear_independent_of_cover this
  have hOtherQIndepPair : Indep Q' (pair2 F F') := by
    have := Locality.nondegenerate_comp_equiv hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (pair2 (pair2 F F') Q) := Uniform2.linear_independent_of_cover this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have hFDeterminedByPair : determinedBy F (pair2 F F') := fun _ _ h => congrArg Prod.fst h
  have hOtherFDeterminedByPair : determinedBy F' (pair2 F F') := fun _ _ h => congrArg Prod.snd h
  have hPairDeterminedByTriple : determinedBy (pair2 F F') (pair2 (pair2 F F') Q') := fun _ _ h => congrArg Prod.fst h
  have hOtherQDeterminedByTriple : determinedBy Q' (pair2 (pair2 F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : determinedBy (fun o => F o + F' o) (pair2 F F') := fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(partitionElement_pair_of_indep (Uniform2.linear_independent_of_cover hFQNondeg)).1, (partitionElement_pair_of_indep (Uniform2.linear_independent_of_cover hOtherFQNondeg)).1, smul_box, smul_box]
  have hMinATheta : ∀ α, IsDecreasingProfile n (fun i μ => min (A α i μ) θ) := fun α => isDecreasingProfile_min_const (hA α) θ
  have hSubATheta : ∀ α, IsDecreasingProfile n (fun i μ => A α i μ - θ) := fun α => isDecreasingProfile_tsub (hA α) θ
  have hCone6 := Cone.vector_layeredSum_threshold_split hDensity4 hA hT hFFPairNondeg (θ := θ)
  set m := Cone.coneSum2 hDensity4 n A (fun o => F o + F' o) with hm
  set c := Cone.coneSum2 hDensity4 n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.coneSum2 hDensity4 n (fun α i μ => A α i μ - θ) F' with hl
  have hMFixedByPair : Invariant2 (pair2 F F') m := (Cone.cone_sum_fixed_by_stabilizer hDensity4 hA (EquivariantPartitions.nondegenerate_pair_add_left hFFPairNondeg)).mono hsum
  have hCFixedByPair : Invariant2 (pair2 F F') c := (Cone.cone_sum_fixed_by_stabilizer hDensity4 hMinATheta hF).mono hFDeterminedByPair
  have fl : Invariant2 (pair2 F F') l := (Cone.cone_sum_fixed_by_stabilizer hDensity4 hSubATheta hF').mono hOtherFDeterminedByPair
  have hTFixedByPair : Invariant2 (pair2 F F') (T • partitionValue W F) := (TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hF.1) T).mono hFDeterminedByPair
  have hThetaFixedByPair : Invariant2 (pair2 F F') (θ • partitionValue W F') := (TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hF'.1) θ).mono hOtherFDeterminedByPair
  have hScaledQProperty : InFixedPolar (T • partitionValue W Q) := (polar_partitionElement hQ.1).smul T
  have nb : InFixedPolar (θ • partitionValue W Q') := (polar_partitionElement hQ'.1).smul θ
  have fa : Invariant2 Q (T • partitionValue W Q) := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hQ.1) T
  have fb : Invariant2 Q' (θ • partitionValue W Q') := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hQ'.1) θ
  have up : ∀ {x : W.M.F}, Invariant2 (pair2 F F') x → Invariant2 (pair2 (pair2 F F') Q') x := fun h => h.mono hPairDeterminedByTriple
  have hThetaQFixedByTriple : Invariant2 (pair2 (pair2 F F') Q') (θ • partitionValue W Q') := fb.mono hOtherQDeterminedByTriple
  have L1 : m ⊞₂ (θ • partitionValue W F' ⊞₂ θ • partitionValue W Q') = θ • partitionValue W Q' ⊞₂ (m ⊞₂ θ • partitionValue W F') := by
    rw [box_comm (θ • partitionValue W F') (θ • partitionValue W Q')]
    exact (TowerApproximation.box_interchange_of_indep hOtherQIndepPair nb fb hMFixedByPair hThetaFixedByPair).symm
  have L2 : (θ • partitionValue W Q' ⊞₂ (m ⊞₂ θ • partitionValue W F')) ⊞₂ (T • partitionValue W F ⊞₂ T • partitionValue W Q) =
      T • partitionValue W Q ⊞₂ ((θ • partitionValue W Q' ⊞₂ (m ⊞₂ θ • partitionValue W F')) ⊞₂ T • partitionValue W F) := by
    rw [box_comm (T • partitionValue W F) (T • partitionValue W Q)]
    exact (TowerApproximation.box_interchange_of_indep hQIndepTriple hScaledQProperty fa
      (TowerApproximation.fixed_box hThetaQFixedByTriple (up (TowerApproximation.fixed_box hMFixedByPair hThetaFixedByPair))) (up hTFixedByPair)).symm
  have hThetaQRegroup : (θ • partitionValue W Q' ⊞₂ (m ⊞₂ θ • partitionValue W F')) ⊞₂ T • partitionValue W F =
      θ • partitionValue W Q' ⊞₂ ((m ⊞₂ θ • partitionValue W F') ⊞₂ T • partitionValue W F) :=
    ((dist_box_and_assoc_of_indep hOtherQIndepPair nb fb (TowerApproximation.fixed_box hMFixedByPair hThetaFixedByPair) hTFixedByPair).2).symm
  have hMoveTQLeft : c ⊞₂ (T • partitionValue W F ⊞₂ T • partitionValue W Q) = T • partitionValue W Q ⊞₂ (c ⊞₂ T • partitionValue W F) := by
    rw [box_comm (T • partitionValue W F) (T • partitionValue W Q)]
    exact (TowerApproximation.box_interchange_of_indep hQIndepTriple hScaledQProperty fa (up hCFixedByPair) (up hTFixedByPair)).symm
  have hMoveThetaQLeft : l ⊞₂ (θ • partitionValue W F' ⊞₂ θ • partitionValue W Q') = θ • partitionValue W Q' ⊞₂ (l ⊞₂ θ • partitionValue W F') := by
    rw [box_comm (θ • partitionValue W F') (θ • partitionValue W Q')]
    exact (TowerApproximation.box_interchange_of_indep hOtherQIndepPair nb fb fl hThetaFixedByPair).symm
  have hCombinedRegroup : (T • partitionValue W Q ⊞₂ (c ⊞₂ T • partitionValue W F)) ⊞₂ (θ • partitionValue W Q' ⊞₂ (l ⊞₂ θ • partitionValue W F')) =
      T • partitionValue W Q ⊞₂ ((c ⊞₂ T • partitionValue W F) ⊞₂ (θ • partitionValue W Q' ⊞₂ (l ⊞₂ θ • partitionValue W F'))) :=
    ((dist_box_and_assoc_of_indep hQIndepTriple hScaledQProperty fa (up (TowerApproximation.fixed_box hCFixedByPair hTFixedByPair))
      (TowerApproximation.fixed_box hThetaQFixedByTriple (up (TowerApproximation.fixed_box fl hThetaFixedByPair)))).2).symm
  have hInnerRegroup : (c ⊞₂ T • partitionValue W F) ⊞₂ (θ • partitionValue W Q' ⊞₂ (l ⊞₂ θ • partitionValue W F')) =
      θ • partitionValue W Q' ⊞₂ ((c ⊞₂ T • partitionValue W F) ⊞₂ (l ⊞₂ θ • partitionValue W F')) :=
    (TowerApproximation.box_interchange_of_indep hOtherQIndepPair nb fb (TowerApproximation.fixed_box hCFixedByPair hTFixedByPair) (TowerApproximation.fixed_box fl hThetaFixedByPair)).symm
  rw [L1, L2, hThetaQRegroup, hMoveTQLeft, hMoveThetaQLeft, hCombinedRegroup, hInnerRegroup, hCone6]


theorem dist_cone_split_le {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, A α 0 μ ≤ T) {I I' : Finset CoordSlot} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : SampleDomain → Γ} {X' : SampleDomain → Γ'} (hDataZ : determinedBy Z (restrictTo I)) (hZ' : determinedBy (restrictTo I) Z) (hX : determinedBy X' (restrictTo I'))
    (hX' : determinedBy (restrictTo I') X') {Θ targetType : Type} [Fintype Θ] [Fintype targetType] {F F' : SampleDomain → σ → ZMod (p ^ n)}
    {Q : SampleDomain → Θ} {Q' : SampleDomain → targetType} (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (partitionValue W Z) (partitionValue W (pair2 F Q)) ≤ η₁) (h₁' : dist (partitionValue W X') (partitionValue W (pair2 F' Q')) ≤ η₁)
    (h₂ : dist (Cone.coneSum2 hDensity4 n (fun α i μ => min (A α i μ) θ) F)
      (stabilizerProj Z (Cone.coneSum2 hDensity4 n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.coneSum2 hDensity4 n (fun α i μ => A α i μ - θ) F')
      (stabilizerProj X' (Cone.coneSum2 hDensity4 n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.coneSum2 hDensity4 n A (fun o => F o + F' o) ⊞₂ θ • partitionValue W X') ⊞₂ T • partitionValue W Z) ⊞₂ T • indexElement W I) ⊞₂
        θ • indexElement W I')
      (Cone.coneSum2 hDensity4 n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.coneSum2 hDensity4 n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have hCone6 := cone_split_at_threshold hDensity4 hA hT hU (θ := θ)
  set m := Cone.coneSum2 hDensity4 n A (fun o => F o + F' o) with hm
  set c := Cone.coneSum2 hDensity4 n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.coneSum2 hDensity4 n (fun α i μ => A α i μ - θ) F' with hl
  have hPartitionZEqRestrict : partitionValue W Z = partitionValue W (restrictTo I) := partitionElement_eq_of_refines hDataZ hZ'
  have hPartitionXEqRestrict : partitionValue W X' = partitionValue W (restrictTo I') := partitionElement_eq_of_refines hX hX'
  have hpc : SupportedOn I (stabilizerProj Z c) :=
    Invariant2.supported_on_of_depends_on (EquivariantPartitions.fixed_proj Z c) (RenamingInvariance.dependsOn_of_determinedBy hDataZ (Locality.restrict_dependsOn I))
  have hProjLSupported : SupportedOn I' (stabilizerProj X' l) :=
    Invariant2.supported_on_of_depends_on (EquivariantPartitions.fixed_proj X' l) (RenamingInvariance.dependsOn_of_determinedBy hX (Locality.restrict_dependsOn I'))
  have hPartitionEstimate := add_cancel_disjoint_blocks hd hpc hProjLSupported θ T
  rw [← hPartitionZEqRestrict, ← hPartitionXEqRestrict] at hPartitionEstimate
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have hTNonneg : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • partitionValue W X') ⊞₂ T • partitionValue W Z) ⊞₂ T • indexElement W I) ⊞₂ θ • indexElement W I')
      ((((m ⊞₂ θ • partitionValue W (pair2 F' Q')) ⊞₂ T • partitionValue W (pair2 F Q)) ⊞₂ T • indexElement W I) ⊞₂ θ • indexElement W I') ≤
      θ * η₁ + T * η₁ := by
    refine (dist_add_right_le _ _ _).trans ((dist_add_right_le _ _ _).trans ((dist_box_eq_of_compatible _ _ _ _).trans ?_))
    refine add_le_add ((dist_box_eq_of_compatible _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left h₁ hTNonneg
  have d2 : dist ((((c ⊞₂ T • partitionValue W (pair2 F Q)) ⊞₂ (l ⊞₂ θ • partitionValue W (pair2 F' Q'))) ⊞₂ T • indexElement W I) ⊞₂ θ • indexElement W I')
      ((((c ⊞₂ T • partitionValue W Z) ⊞₂ (l ⊞₂ θ • partitionValue W X')) ⊞₂ T • indexElement W I) ⊞₂ θ • indexElement W I') ≤
      T * η₁ + θ * η₁ := by
    refine (dist_add_right_le _ _ _).trans ((dist_add_right_le _ _ _).trans ((dist_box_eq_of_compatible _ _ _ _).trans ?_))
    refine add_le_add ((dist_box_eq_of_compatible _ _ _ _).trans ?_) ((dist_box_eq_of_compatible _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, MetricCone.dist_smul_smul, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ hTNonneg
    · rw [dist_self, zero_add, MetricCone.dist_smul_smul, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • partitionValue W Z) ⊞₂ (l ⊞₂ θ • partitionValue W X')) ⊞₂ T • indexElement W I) ⊞₂ θ • indexElement W I')
      ((((stabilizerProj Z c ⊞₂ T • partitionValue W Z) ⊞₂ (stabilizerProj X' l ⊞₂ θ • partitionValue W X')) ⊞₂ T • indexElement W I) ⊞₂ θ • indexElement W I') ≤
      η₂ + η₂ := by
    refine (dist_add_right_le _ _ _).trans ((dist_add_right_le _ _ _).trans ((dist_box_eq_of_compatible _ _ _ _).trans ?_))
    exact add_le_add ((dist_add_right_le _ _ _).trans h₂) ((dist_add_right_le _ _ _).trans h₂')
  have hProjSumDistLe : dist (stabilizerProj Z c ⊞₂ stabilizerProj X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [hCone6] at d1
  rw [hPartitionEstimate] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 hProjSumDistLe)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end ZeroEstimates
