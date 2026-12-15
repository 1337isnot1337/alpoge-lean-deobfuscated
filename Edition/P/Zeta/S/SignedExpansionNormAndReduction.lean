/- Reading edition
Shows that reduced top and negated signed digit expansion components cancel under box
addition, have equal norm from zero, and bounds a partition element squared norm by the
log cardinality.
-/

module
public import P.Zeta.S.ShearedBoxFamilies
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.Auxiliary.C.ConeInputAndLocalPlaceData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem reduceFiltration_top_box_neg (w : ZeroEstimates.Setup2) (P : Nat.Primes) (B : SignedDigitExpansion) :
    w.A.restrictValue P (B.top w.A.toEquivariantModel) ⊞₂ w.A.restrictValue P (B.neg2 w.A.toEquivariantModel) = 0 := by
  have hDataZ : B.Is (Quotient.mk'' : SampleDomain → Quotient B.coord3) := Setoid.ker_mk_eq B.coord3
  have htop : w.A.restrictValue P (B.top w.A.toEquivariantModel) = B.top (w.A.res P) := by
    rw [hDataZ.top, reduce_partitionElement P hDataZ.compare_of_coordinate_dependence, ← hDataZ.top]
  have hneg : w.A.restrictValue P (B.neg2 w.A.toEquivariantModel) = B.neg2 (w.A.res P) := by
    unfold SignedDigitExpansion.neg2 indexElement
    rw [reduce_smul_action, ArithmeticModel.reduce_filtration_of_adapted _ _ (negStep_top_adapted _)]
  rw [htop, hneg, box_comm]
  exact DigitPartitions.neg_box_top2 (W := w.A.res P) B

theorem normFromZero_neg_eq_top (w : ZeroEstimates.Setup2) (B : SignedDigitExpansion) : norm2 (B.neg2 w.A.toEquivariantModel) = norm2 (B.top w.A.toEquivariantModel) := by
  have hnt : B.neg2 w.A.toEquivariantModel ⊞₂ B.top w.A.toEquivariantModel = 0 := DigitPartitions.neg_box_top2 (W := w.A.toEquivariantModel) B
  have hsq : norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 + norm2 (B.top w.A.toEquivariantModel) ^ 2 +
      2 * pairing2 (B.neg2 w.A.toEquivariantModel) (B.top w.A.toEquivariantModel) = 0 := by
    rw [← normOf_box_sq, hnt, normOf_zero]
    ring
  have hip := abs_inner_le_norm_mul_norm (B.neg2 w.A.toEquivariantModel) (B.top w.A.toEquivariantModel)
  have hNegNormProductLe : -(norm2 (B.neg2 w.A.toEquivariantModel) * norm2 (B.top w.A.toEquivariantModel)) ≤
      pairing2 (B.neg2 w.A.toEquivariantModel) (B.top w.A.toEquivariantModel) := by
    linarith [neg_abs_le (pairing2 (B.neg2 w.A.toEquivariantModel) (B.top w.A.toEquivariantModel))]
  have h1 : (norm2 (B.neg2 w.A.toEquivariantModel) - norm2 (B.top w.A.toEquivariantModel)) ^ 2 ≤ 0 := by nlinarith
  have h2 : norm2 (B.neg2 w.A.toEquivariantModel) - norm2 (B.top w.A.toEquivariantModel) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

theorem partitionElement_norm_sq_le_log_card (w : ZeroEstimates.Setup2) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (B : SignedDigitExpansion) (Z : SampleDomain → Γ)
    (hB : B.Is Z) (hDataZ : Uniform2 Z) (f : Γ → Δ) :
    norm2 (partitionValue w.A.toEquivariantModel (fun o => f (Z o))) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  have hloc : Loc Z := hB.compare_of_coordinate_dependence
  have hl : Loc (fun o => f (Z o)) := hloc.comp f
  calc norm2 (partitionValue w.A.toEquivariantModel (fun o => f (Z o))) ^ 2 = H (fun o => f (Z o)) := normFromZero_partitionElement_sq hl
    _ ≤ H Z := entropy_le_of_measurable hloc (Locality.determined_comp Z f)
    _ = Real.log (Fintype.card Γ) := hDataZ.H

end ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound
