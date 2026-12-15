/- Reading edition
Proves scaling compatibility of stabilizer projection and cut-out, additivity of partition
elements under independence, and that regularization fixes split values, vanishes on zero,
decreases norm, and commutes with scaling.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

variable {Γ Θ targetType : Type} [Fintype Γ] [Fintype Θ] [Fintype targetType]

private theorem stabilizerProj_smul2 (Z : SampleDomain → Γ) (c : ℝ≥0) (z : w.A.M.F) : stabilizerProj Z (c • z) = c • stabilizerProj Z z := by
  have hp := subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 z
  have hp1 : Invariant2 Z (stabilizerProj Z z) := hp.1
  have hp2 : pairing2 z (stabilizerProj Z z) = norm2 (stabilizerProj Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, Invariant2 Z u → pairing2 z u ≤ pairing2 (stabilizerProj Z z) u := fun u hu => hp.2.2.1 u hu
  refine EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 ((stabilizer_fixed_closed_subcone Z).1.smul c _ hp1)
    (fun v hWitness => ?_) ?_
  · rw [MetricCone.inner_smul_left2, MetricCone.inner_smul_left2]
    exact mul_le_mul_of_nonneg_left (hp3 v hWitness) (NNReal.coe_nonneg c)
  · rw [MetricCone.normOf_smul, MetricCone.inner_smul_smul, hp2]
    exact le_of_eq (by ring)

private theorem cutOut_smul2 {X : SampleDomain → Γ} (hX : Uniform2 X) {u : w.A.M.F} (hu : Invariant2 X u) (θ c : ℝ≥0) :
    cut2 w.A.toEquivariantModel (c * θ) (c • u) = c • cut2 w.A.toEquivariantModel θ u := by
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hcu : Invariant2 X (c • u) := (stabilizer_fixed_closed_subcone X).1.smul c _ hu
  rw [signedStep_eq hB hcu (c * θ), signedStep_eq hB hu θ, mul_smul, ← MetricCone.smul_box, stabilizerProj_smul2]

private theorem cut_out_in_weight_box_add_partition (θ : ℝ≥0) {X : SampleDomain → Γ} (hX : Uniform2 X) {v : w.A.M.F} (hWitness : Invariant2 X v) :
    cut2 w.A.toEquivariantModel θ (v ⊞₂ θ • partitionValue w.A.toEquivariantModel X) = v := by
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hSmulPartitionFixed : Invariant2 X (θ • partitionValue w.A.toEquivariantModel X) := (stabilizer_fixed_closed_subcone X).1.smul θ _ (partitionElement_fixedByStabilizer hX.1)
  have hu : Invariant2 X (v ⊞₂ θ • partitionValue w.A.toEquivariantModel X) := (stabilizer_fixed_closed_subcone X).1.box _ hWitness _ hSmulPartitionFixed
  rw [signedStep_eq hB hu θ, ← SignedDigitExpansion.Is.top (W := w.A.toEquivariantModel) hB]
  have hTopAddEqZero : B.top w.A.toEquivariantModel ⊞₂ B.neg2 w.A.toEquivariantModel = 0 := SignedDigitExpansion.of_equiv2 B
  have hp : Orthogonal2 (B.top w.A.toEquivariantModel) (B.neg2 w.A.toEquivariantModel) v :=
    DigitPartitions.orthogonal_top_neg (DigitPartitions.on_of_fixed hB hWitness)
  have h1 := (Orthogonal2.box_smul_add_and_cancel hTopAddEqZero hp 0 θ).2
  rw [zero_add, MetricCone.zero_smul2, MetricCone.box_zero] at h1
  rw [h1]
  exact EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone X).1 (stabilizer_fixed_closed_subcone X).2 hWitness (fun v _ => le_rfl) (inner_self _).ge

private theorem partition_add_of_indep {φ : Γ → Θ} {ψ : Γ → targetType} (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : SampleDomain → Γ) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    partitionValue w.A.toEquivariantModel (fun o => φ (X o)) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => ψ (X o)) =
      partitionValue w.A.toEquivariantModel X := by
  rw [← (partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hI).1]
  exact partitionElement_eq_of_refines
    (fun ω ω' e => by
      show (φ (X ω), ψ (X ω)) = (φ (X ω'), ψ (X ω'))
      rw [e])
    (fun ω ω' e => hinj e)

theorem regularize_Y_eq_of_split (ρ : ℝ≥0) {φ : Γ → Θ} {ψ : Γ → targetType} (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o)))
    {x x' : w.A.M.F} (hx : Invariant2 (fun o => φ (X o)) x) (hx' : Invariant2 (fun o => ψ (X o)) x') (hm : x.mean2 = 0)
    (hm' : x'.mean2 = 0) (hy : y.Y X = x ⊞₂ x') : (doubleReweightAndCut ρ φ ψ y).Y X = y.Y X := by
  have hIFirst := hI.1
  have hZ' := hI.2.1
  have hF : Invariant2 (fun o => φ (X o)) (ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) :=
    (stabilizer_fixed_closed_subcone _).1.smul ρ _ (partitionElement_fixedByStabilizer hIFirst)
  have hF' : Invariant2 (fun o => ψ (X o)) (ρ • partitionValue w.A.toEquivariantModel fun o => ψ (X o)) :=
    (stabilizer_fixed_closed_subcone _).1.smul ρ _ (partitionElement_fixedByStabilizer hZ')
  have hSmulPartitionInFixedPolar : InFixedPolar (ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) :=
    (polar_of_mean_zero_of_dimensionProduct w.A.prod (partitionElement_firstMoment_zero _ hIFirst)).smul ρ
  have hnx : InFixedPolar x := polar_of_mean_zero_of_dimensionProduct w.A.prod hm
  have hSumPolar : InFixedPolar (x ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) :=
    polar_of_mean_zero_of_dimensionProduct w.A.prod (by rw [Filtration2.degree_box, hm, hSmulPartitionInFixedPolar.mean2, add_zero])
  have hZeroInFixedPolar : InFixedPolar (0 : w.A.M.F) := polar_of_mean_zero_of_dimensionProduct w.A.prod zero_firstMoment
  have hSumZeroPolar : InFixedPolar ((x ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) ⊞₂ 0) := by
    rw [MetricCone.box_zero]; exact hSumPolar
  have e1 := (indep_product_formulas hI hnx hSmulPartitionInFixedPolar hSumPolar hx hF hx' (stabilizer_fixed_closed_subcone _).1.zero).2.2
  simp only [MetricCone.box_zero] at e1
  have e2 := (indep_product_formulas hI hSumPolar hZeroInFixedPolar hSumZeroPolar ((stabilizer_fixed_closed_subcone _).1.box _ hx _ hF) (stabilizer_fixed_closed_subcone _).1.zero hx'
    hF').2.2
  simp only [MetricCone.zero_box, MetricCone.box_zero] at e2
  have hLastCondition := (indep_product_formulas hI hnx hSmulPartitionInFixedPolar hSumPolar hx hF hx' hF').2.2
  have hWitness : Invariant2 X (x ⊞₂ x') := by rw [← hy]; exact y.fix X hX
  show cut2 w.A.toEquivariantModel ρ ((y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) ⊞₂
    ρ • partitionValue w.A.toEquivariantModel fun o => ψ (X o)) = y.Y X
  rw [hy, e1, e2, ← hLastCondition, ← MetricCone.smul_box, partition_add_of_indep hinj X hI]
  exact cut_out_in_weight_box_add_partition ρ hX hWitness

theorem regularize_zero (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → targetType) (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : SampleDomain → Γ) (hX : Uniform2 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    (doubleReweightAndCut ρ φ ψ (topPath : StructuralData w Γ)).Y X = 0 := by
  show cut2 w.A.toEquivariantModel ρ (((0 : w.A.M.F) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) ⊞₂
    ρ • partitionValue w.A.toEquivariantModel fun o => ψ (X o)) = 0
  rw [MetricCone.zero_box, ← MetricCone.smul_box, partition_add_of_indep hinj X hI]
  have h := cut_out_in_weight_box_add_partition ρ hX ((stabilizer_fixed_closed_subcone X).1.zero : Invariant2 X (0 : w.A.M.F))
  rwa [MetricCone.zero_box] at h

theorem norm_regularize_le (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → targetType) (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    norm2 ((doubleReweightAndCut ρ φ ψ y).Y X) ≤ norm2 (y.Y X) := by
  set a := ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)
  set b := ρ • partitionValue w.A.toEquivariantModel fun o => ψ (X o)
  have hu : Invariant2 X ((y.Y X ⊞₂ a) ⊞₂ b) := (reweight ρ ψ (reweight ρ φ y)).fix X hX
  have hu0 : Invariant2 X (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) := (reweight ρ ψ (reweight ρ φ (topPath : StructuralData w Γ))).fix X hX
  have h0 : cut2 w.A.toEquivariantModel ρ (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) = 0 := regularize_zero ρ φ ψ hinj X hX hI
  have hl := dist_weight_cut_le (W := w.A.toEquivariantModel) (hu.fixed_by_finite_coord_stabilizer hX.1) (hu0.fixed_by_finite_coord_stabilizer hX.1) ρ
  rw [h0] at hl
  have hBoxDistB := MetricCone.dist_box_eq_of_compatible (y.Y X ⊞₂ a) b ((0 : w.A.M.F) ⊞₂ a) b
  have hBoxDistA := MetricCone.dist_box_eq_of_compatible (y.Y X) a 0 a
  rw [dist_self, add_zero] at hBoxDistB hBoxDistA
  exact hl.trans (hBoxDistB.trans hBoxDistA)

theorem regularize_smul (ρ c : ℝ≥0) (hc : 0 < c) (φ : Γ → Θ) (ψ : Γ → targetType) (y : StructuralData w Γ) (X : SampleDomain → Γ)
    (hX : Uniform2 X) : (doubleReweightAndCut (c * ρ) φ ψ (y.smul c)).Y X = c • (doubleReweightAndCut ρ φ ψ y).Y X := by
  show cut2 w.A.toEquivariantModel (c * ρ) ((c • y.Y X ⊞₂ (c * ρ) • partitionValue w.A.toEquivariantModel fun o => φ (X o)) ⊞₂
      (c * ρ) • partitionValue w.A.toEquivariantModel fun o => ψ (X o)) =
    c • cut2 w.A.toEquivariantModel ρ ((y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) ⊞₂
      ρ • partitionValue w.A.toEquivariantModel fun o => ψ (X o))
  rw [mul_smul, mul_smul, ← MetricCone.smul_box, ← MetricCone.smul_box]
  exact cutOut_smul2 hX ((reweight ρ ψ (reweight ρ φ y)).fix X hX) ρ c

end TransferCertificate

end ZetaTheory
