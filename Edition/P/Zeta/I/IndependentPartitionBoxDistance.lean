/- Reading edition
Bounds the squared distance between successive additions of independent partitions and
addition of their joint partition by twice the increase in a Gram pairing.
-/

module

public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.PartitionIteration

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace

variable (A : ArithmeticModel) {Γ Δ : Type}

theorem dist_sq_box_pair_le_gram_increase {U : SampleDomain → Γ} {V : SampleDomain → Δ} (hUV : Indep U V) (f : A.M.F) :
    dist ((f ⊞₂ partitionValue A.toEquivariantModel U) ⊞₂ partitionValue A.toEquivariantModel V) (f ⊞₂ partitionValue A.toEquivariantModel (pair2 U V)) ^ 2 ≤
      2 * pairing2 (f ⊞₂ partitionValue A.toEquivariantModel U) (partitionValue A.toEquivariantModel V) - 2 * pairing2 f (partitionValue A.toEquivariantModel V) := by
  have hU : Loc U := hUV.1
  have hV : Loc V := hUV.2.1
  have hLocPair6 : Loc (pair2 U V) := FiniteProbability.loc_comp_binary hU hV Prod.mk
  obtain ⟨hP, hP0⟩ := partitionElement_pair_of_indep (W := A.toEquivariantModel) hUV
  have hPairNormSq : norm2 (partitionValue A.toEquivariantModel (pair2 U V)) ^ 2 = H U + H V := by
    rw [hP, normOf_box_sq, normFromZero_partitionElement_sq hU, normFromZero_partitionElement_sq hV, hP0]; ring
  have hGramUPair : pairing2 (partitionValue A.toEquivariantModel U) (partitionValue A.toEquivariantModel (pair2 U V)) = H U := by
    rw [inner_comm]; exact gram_partitionElement_of_coarser hLocPair6 (fst_factors_through_pair _ _)
  have hGramVPair : pairing2 (partitionValue A.toEquivariantModel V) (partitionValue A.toEquivariantModel (pair2 U V)) = H V := by
    rw [inner_comm]; exact gram_partitionElement_of_coarser hLocPair6 (snd_factors_through_pair _ _)
  have e1 := dist_sq_eq_norm_sq_sub_inner ((f ⊞₂ partitionValue A.toEquivariantModel U) ⊞₂ partitionValue A.toEquivariantModel V)
    (f ⊞₂ partitionValue A.toEquivariantModel (pair2 U V))
  have e2 := normOf_box_sq (f ⊞₂ partitionValue A.toEquivariantModel U) (partitionValue A.toEquivariantModel V)
  have hBoxUNormSq := normOf_box_sq f (partitionValue A.toEquivariantModel U)
  have hBoxPairNormSq := normOf_box_sq f (partitionValue A.toEquivariantModel (pair2 U V))
  have hPartitionUNormSq := normFromZero_partitionElement_sq (W := A.toEquivariantModel) hU
  have hPartitionVNormSq := normFromZero_partitionElement_sq (W := A.toEquivariantModel) hV
  have hInnerBoxPairBoxUV := inner_box_left_of_compatible (f ⊞₂ partitionValue A.toEquivariantModel (pair2 U V)) (f ⊞₂ partitionValue A.toEquivariantModel U) (partitionValue A.toEquivariantModel V)
  have hInnerBoxPairFU := inner_box_left_of_compatible (f ⊞₂ partitionValue A.toEquivariantModel (pair2 U V)) f (partitionValue A.toEquivariantModel U)
  have hInnerUFPair := inner_box_left_of_compatible (partitionValue A.toEquivariantModel U) f (partitionValue A.toEquivariantModel (pair2 U V))
  have hInnerVFPair := inner_box_left_of_compatible (partitionValue A.toEquivariantModel V) f (partitionValue A.toEquivariantModel (pair2 U V))
  have hFPairSpec := AuxiliaryTheory.MetricCone.MetricCone2.gram_box_self_right f (partitionValue A.toEquivariantModel (pair2 U V))
  have c1 := inner_comm ((f ⊞₂ partitionValue A.toEquivariantModel U) ⊞₂ partitionValue A.toEquivariantModel V) (f ⊞₂ partitionValue A.toEquivariantModel (pair2 U V))
  have c2 := inner_comm (f ⊞₂ partitionValue A.toEquivariantModel (pair2 U V)) f
  have hInnerCommBoxPairU := inner_comm (f ⊞₂ partitionValue A.toEquivariantModel (pair2 U V)) (partitionValue A.toEquivariantModel U)
  have hInnerCommBoxPairV := inner_comm (f ⊞₂ partitionValue A.toEquivariantModel (pair2 U V)) (partitionValue A.toEquivariantModel V)
  have hInnerCommBoxUV := inner_comm (f ⊞₂ partitionValue A.toEquivariantModel U) (partitionValue A.toEquivariantModel V)
  have hInnerCommFU := inner_comm f (partitionValue A.toEquivariantModel U)
  have hInnerCommFV := inner_comm f (partitionValue A.toEquivariantModel V)
  have hInnerCommFPair := inner_comm f (partitionValue A.toEquivariantModel (pair2 U V))
  nlinarith

end ZetaTheory.SelectedCoordinatePairs.PartitionIteration
