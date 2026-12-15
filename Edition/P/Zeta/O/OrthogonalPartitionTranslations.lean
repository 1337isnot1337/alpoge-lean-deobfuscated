/- Reading edition
Shows that stabilizer-fixed or adapted elements satisfy partition orthogonality and that
adding the same scaled partition preserves distances between orthogonal elements under
locality.
-/

module

public import P.Auxiliary.D.DenseEquivariantModelPredicates
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeMetricSpacesAndBoxSumsPart2
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.Auxiliary.O.OrthogonalCoreCompatibleFamily
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.Auxiliary.O.OrthogonalScalarShiftsOfFlatCones

@[expose] public section

open scoped NNReal
noncomputable section
namespace ZetaTheory.IsSaturated2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ : Type}

private theorem partition_box_neg_eq_zero {B : SignedDigitExpansion} {X : SampleDomain → Γ} (hB : B.Is X) : partitionValue W X ⊞₂ B.neg2 W = 0 := by
  rw [← SignedDigitExpansion.Is.top (W := W) hB, box_comm]
  exact DigitPartitions.neg_box_top2 B

theorem orthogonal_of_fixed_by_stabilizer {B : SignedDigitExpansion} {X : SampleDomain → Γ} (hB : B.Is X) {y : W.M.F} (hy : Invariant2 X y) :
    Orthogonal2 (partitionValue W X) (B.neg2 W) y := by
  have h := DigitPartitions.orthogonal_top_neg (W := W) (DigitPartitions.on_of_fixed hB hy)
  rwa [SignedDigitExpansion.Is.top (W := W) hB] at h

theorem orthogonal_of_adapted {B : SignedDigitExpansion} {X : SampleDomain → Γ} (hB : B.Is X) {y : W.M.F} (hy : B.IsAdapted W y) :
    Orthogonal2 (partitionValue W X) (B.neg2 W) y := by
  have h := (Filtration2.IsOpposite.compatible_iff_params_ok (SignedDigitExpansion.of_equiv2 (W := W) B)).1 (SignedDigitExpansion.cancelsOnSteps_of_adapted hy)
  rwa [SignedDigitExpansion.Is.top (W := W) hB] at h

theorem orthogonal_box_add {B : SignedDigitExpansion} {X : SampleDomain → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : Orthogonal2 (partitionValue W X) (B.neg2 W) α) (hβ : Orthogonal2 (partitionValue W X) (B.neg2 W) β) :
    Orthogonal2 (partitionValue W X) (B.neg2 W) (α ⊞₂ β) := by
  exact Orthogonal2.box (partition_box_neg_eq_zero hB) hα hβ

theorem gram_box_smul_partition {B : SignedDigitExpansion} {X : SampleDomain → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : Orthogonal2 (partitionValue W X) (B.neg2 W) α) (hβ : Orthogonal2 (partitionValue W X) (B.neg2 W) β) (t : ℝ≥0) :
    pairing2 α (β ⊞₂ t • partitionValue W X) = pairing2 α β + t * pairing2 α (partitionValue W X) := by
  exact Orthogonal2.gram_box_smul_of_orthogonal2 (partition_box_neg_eq_zero hB) hβ hα t

theorem dist_box_smul_partition_eq {B : SignedDigitExpansion} {X : SampleDomain → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : Orthogonal2 (partitionValue W X) (B.neg2 W) α) (hβ : Orthogonal2 (partitionValue W X) (B.neg2 W) β) (t : ℝ≥0) :
    dist (α ⊞₂ t • partitionValue W X) (β ⊞₂ t • partitionValue W X) = dist α β := by
  exact Orthogonal2.dist_box_eq_of_compatible (smul_box_eq_zero (partition_box_neg_eq_zero hB) t) (hα.smul_left2 t) (hβ.smul_left2 t)

end ZetaTheory.IsSaturated2
