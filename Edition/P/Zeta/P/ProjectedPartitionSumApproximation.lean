/- Reading edition
Proves one theorem, `dist_projected_partition_sum_le`, with three distance bounds. Assumes `hU :
Uniform2 fun ω => (B' ω, Z ω, D ω)`. Assumes `a.mean2 = 0`, `a₂.mean2 = 0`, `Invariant2 (pair2
B' Z) a`, and `Invariant2 (pair2 (fun ω => D ω + ι (B' ω)) Z) a₂`. Assumes `dist (a ⊞₂
partitionValue A.toEquivariantModel D) (a₂ ⊞₂ partitionValue A.toEquivariantModel D) ≤ e`.
Assumes `pairing2 a (partitionValue A.toEquivariantModel B') ≤ o`. The proof sets `shiftedD :=
fun ω => D ω + ι (B' ω)`. The first conclusion bounds the distance from `a ⊞₂ partitionValue
A.toEquivariantModel B'` to `stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel (fun ω
=> D ω + ι (B' ω))) ⊞₂ partitionValue A.toEquivariantModel B'` by `e + Real.sqrt (2 * o + 2 * e
* Real.sqrt (H B'))`. The second conclusion bounds the distance between the two `stabilizerProj
Z` terms by the same expression. The third conclusion bounds the distance from `a ⊞₂
partitionValue A.toEquivariantModel B'` to `stabilizerProj Z (a ⊞₂ partitionValue
A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel B'` by twice that expression.
Assumes imported uniformity, independence, fixed-polar, partition-value, and projection results.
Warning: `nondegenerate_comp_equiv`, `nondegenerate_pair_iff`, `nondegenerate_fst_of_pair`, and
`hPairBDNondegenerate` concern `Uniform2` uniformity or independence, not nondegeneracy.
`hYFixed4` is invariance of `a₂`; there is no `Y` in its statement.
-/

module

public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace

variable (A : ArithmeticModel) {Γ Θ G : Type} [Fintype Γ] [Fintype Θ] [Fintype G] [AddCommGroup G]

theorem dist_projected_partition_sum_le {B' : SampleDomain → Γ} {Z : SampleDomain → Θ} {D : SampleDomain → G}
    (hU : Uniform2 fun ω => (B' ω, Z ω, D ω)) (ι : Γ → G) {a a₂ : A.M.F} (ha : a.mean2 = 0)
    (hFixed : Invariant2 (pair2 B' Z) a) (ha₂ : a₂.mean2 = 0)
    (hYFixed4 : Invariant2 (pair2 (fun ω => D ω + ι (B' ω)) Z) a₂) {e o : ℝ}
    (hd : dist (a ⊞₂ partitionValue A.toEquivariantModel D) (a₂ ⊞₂ partitionValue A.toEquivariantModel D) ≤ e)
    (hip : pairing2 a (partitionValue A.toEquivariantModel B') ≤ o) :
    dist (a ⊞₂ partitionValue A.toEquivariantModel B')
        (stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel (fun ω => D ω + ι (B' ω))) ⊞₂ partitionValue A.toEquivariantModel B') ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (stabilizerProj Z (a ⊞₂ partitionValue A.toEquivariantModel B'))
        (stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel (fun ω => D ω + ι (B' ω)))) ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (a ⊞₂ partitionValue A.toEquivariantModel B') (stabilizerProj Z (a ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel B') ≤
        2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B'))) := by
  classical
  set shiftedD : SampleDomain → G := fun ω => D ω + ι (B' ω) with hShiftedDEq
  have hUniformPairBZD : Uniform2 (pair2 (pair2 B' Z) D) := nondegenerate_comp_equiv hU (Equiv.prodAssoc Γ Θ G).symm
  let e2 : Γ × Θ × G ≃ Γ × G × Θ :=
    { toFun := fun q => (q.1, q.2.2 + ι q.1, q.2.1)
      invFun := fun q => (q.1, q.2.2, q.2.1 - ι q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hUniformPairBShiftedDZ : Uniform2 (pair2 B' (pair2 shiftedD Z)) := nondegenerate_comp_equiv hU e2
  have hI1 : Indep (pair2 B' Z) D := (nondegenerate_pair_iff.1 hUniformPairBZD).2.2
  have hI2 : Indep B' (pair2 shiftedD Z) := (nondegenerate_pair_iff.1 hUniformPairBShiftedDZ).2.2
  have hIndepZ2 : Indep B' Z := hI2.mono (factors_through_self _) (snd_factors_through_pair _ _)
  have hIndepB : Indep B' shiftedD := hI2.mono (factors_through_self _) (fst_factors_through_pair _ _)
  have hIndepD : Indep B' D := hI1.mono (fst_factors_through_pair _ _) (factors_through_self _)
  have hBLoc : Loc B' := hIndepZ2.1
  have hDLoc : Loc D := hIndepD.2.1
  have hLoc9 : Loc shiftedD := hIndepB.2.1
  have hPairBDNondegenerate : Uniform2 (pair2 B' D) :=
    nondegenerate_pair_iff.2 ⟨nondegenerate_fst_of_pair (nondegenerate_pair_iff.1 hUniformPairBZD).1, (nondegenerate_pair_iff.1 hUniformPairBZD).2.1, hIndepD⟩
  have hPairBDLoc : Loc (pair2 B' D) := hPairBDNondegenerate.1
  have hf1 : determinedBy (pair2 B' D) (pair2 shiftedD B') := by
    intro ω ω' h
    simp only [hShiftedDEq, pair2, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact ⟨h2, add_right_cancel h1⟩
  have hf2 : determinedBy (pair2 shiftedD B') (pair2 B' D) := by
    intro ω ω' h
    simp only [hShiftedDEq, pair2, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1, h2], h1⟩
  have hPartitionBPolar : InFixedPolar (partitionValue A.toEquivariantModel B') := polar_partitionElement hBLoc
  have hPartitionDPolar : InFixedPolar (partitionValue A.toEquivariantModel D) := polar_partitionElement hDLoc
  have hPartitionShiftedDPolar : InFixedPolar (partitionValue A.toEquivariantModel shiftedD) := polar_partitionElement hLoc9
  have hPartitionBFixed : Invariant2 B' (partitionValue A.toEquivariantModel B') := partitionElement_fixedByStabilizer hBLoc
  have hPartitionDFixed : Invariant2 D (partitionValue A.toEquivariantModel D) := partitionElement_fixedByStabilizer hDLoc
  have f2 : Invariant2 shiftedD (partitionValue A.toEquivariantModel shiftedD) := partitionElement_fixedByStabilizer hLoc9
  have hPartitionBFixedByPair : Invariant2 (pair2 B' Z) (partitionValue A.toEquivariantModel B') := hPartitionBFixed.mono (fst_factors_through_pair _ _)
  have hPartitionFixedZ : Invariant2 (pair2 shiftedD Z) (partitionValue A.toEquivariantModel shiftedD) := f2.mono (fst_factors_through_pair _ _)
  have hAPolar : InFixedPolar a := polar_of_firstMoment_eq_zero ha
  have hPolarA2 : InFixedPolar a₂ := polar_of_firstMoment_eq_zero ha₂
  have hBoxABPolar : InFixedPolar (a ⊞₂ partitionValue A.toEquivariantModel B') := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, ha, hPartitionBPolar.mean2, add_zero])
  have hPolarBoxA2 : InFixedPolar (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD) := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, ha₂, hPartitionShiftedDPolar.mean2, add_zero])
  have fx : Invariant2 (pair2 B' Z) (a ⊞₂ partitionValue A.toEquivariantModel B') := TowerApproximation.fixed_box hFixed hPartitionBFixedByPair
  have hFixedBoxA2 : Invariant2 (pair2 shiftedD Z) (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD) := TowerApproximation.fixed_box hYFixed4 hPartitionFixedZ
  have hu1 : (a ⊞₂ partitionValue A.toEquivariantModel D) ⊞₂ partitionValue A.toEquivariantModel B' =
      (a ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel D := by
    have := (indep_product_formulas hI1 hAPolar hPartitionBPolar hBoxABPolar hFixed hPartitionBFixedByPair hPartitionDFixed (ImportedChain.fixedByStabilizer_zero D)).2.2
    simpa only [box_zero] using this
  obtain ⟨indepWitness, hPartitionPair⟩ := partitionElement_pair_of_indep (W := A.toEquivariantModel) hIndepD
  have hPartitionPairBox : partitionValue A.toEquivariantModel (pair2 B' D) = partitionValue A.toEquivariantModel shiftedD ⊞₂ partitionValue A.toEquivariantModel B' := by
    rw [partitionElement_eq_of_refines hf1 hf2]; exact (partitionElement_pair_of_indep hIndepB.symm).1
  have hBoxASecondPairEq : a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D) =
      (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD) ⊞₂ partitionValue A.toEquivariantModel B' := by
    have := (indep_product_formulas hI2.symm hPolarA2 hPartitionShiftedDPolar hPolarBoxA2 hYFixed4 hPartitionFixedZ (ImportedChain.fixedByStabilizer_zero B') hPartitionBFixed).2.2
    rw [hPartitionPairBox]; simpa only [box_zero, zero_box] using this
  have hGramBoxADB : pairing2 (a ⊞₂ partitionValue A.toEquivariantModel D) (partitionValue A.toEquivariantModel B') = pairing2 a (partitionValue A.toEquivariantModel B') := by
    rw [box_comm]; exact DigitPartitionGeometry.gram_box_of_indep hI1.symm hPartitionDPolar hPartitionDFixed hFixed hPartitionBFixedByPair
  have hGramBASecondZero : pairing2 (partitionValue A.toEquivariantModel B') a₂ = 0 := by
    have := DigitPartitionGeometry.gram_box_of_indep hI2 hPartitionBPolar hPartitionBFixed (ImportedChain.fixedByStabilizer_zero (pair2 shiftedD Z)) hYFixed4
    simpa only [box_zero, gram_zero_left4] using this
  have hPartitionBNormNonneg : 0 ≤ norm2 (partitionValue A.toEquivariantModel B') := dist_nonneg
  have hnB : norm2 (partitionValue A.toEquivariantModel B') = Real.sqrt (H B') := by
    rw [← normFromZero_partitionElement_sq (W := A.toEquivariantModel) hBLoc, Real.sqrt_sq hPartitionBNormNonneg]
  have hnp : norm2 (partitionValue A.toEquivariantModel (pair2 B' D)) ^ 2 = H B' + H D := by
    rw [indepWitness, normOf_box_sq, normFromZero_partitionElement_sq hBLoc, normFromZero_partitionElement_sq hDLoc, hPartitionPair]; ring
  have hGramDPairEqHD : pairing2 (partitionValue A.toEquivariantModel D) (partitionValue A.toEquivariantModel (pair2 B' D)) = H D := by
    rw [inner_comm]; exact gram_partitionElement_of_coarser hPairBDLoc (snd_factors_through_pair _ _)
  have hGramBPrime : pairing2 (partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel (pair2 B' D)) = H B' := by
    rw [inner_comm]; exact gram_partitionElement_of_coarser hPairBDLoc (fst_factors_through_pair _ _)
  have hd' : dist (a₂ ⊞₂ partitionValue A.toEquivariantModel D) (a ⊞₂ partitionValue A.toEquivariantModel D) ≤ e := by rw [dist_comm]; exact hd
  have hlip : pairing2 (partitionValue A.toEquivariantModel B') (a₂ ⊞₂ partitionValue A.toEquivariantModel D) ≤
      pairing2 (partitionValue A.toEquivariantModel B') (a ⊞₂ partitionValue A.toEquivariantModel D) + Real.sqrt (H B') * e := by
    have h3 := (abs_le.1 (abs_inner_sub_le_norm_mul_dist (partitionValue A.toEquivariantModel B') (a₂ ⊞₂ partitionValue A.toEquivariantModel D)
      (a ⊞₂ partitionValue A.toEquivariantModel D))).2
    have h4 := mul_le_mul_of_nonneg_left hd' hPartitionBNormNonneg
    rw [hnB] at h3 h4
    linarith
  have hk : dist ((a₂ ⊞₂ partitionValue A.toEquivariantModel D) ⊞₂ partitionValue A.toEquivariantModel B')
      (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) ^ 2 ≤ 2 * o + 2 * e * Real.sqrt (H B') := by
    have e1 := dist_sq_eq_norm_sq_sub_inner ((a₂ ⊞₂ partitionValue A.toEquivariantModel D) ⊞₂ partitionValue A.toEquivariantModel B')
      (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D))
    have e2 := normOf_box_sq (a₂ ⊞₂ partitionValue A.toEquivariantModel D) (partitionValue A.toEquivariantModel B')
    have hNormBoxASecondDSq := normOf_box_sq a₂ (partitionValue A.toEquivariantModel D)
    have hNormBoxASecondPairSq := normOf_box_sq a₂ (partitionValue A.toEquivariantModel (pair2 B' D))
    have hPartitionDNormSq := normFromZero_partitionElement_sq (W := A.toEquivariantModel) hDLoc
    have hPartitionBNormSq := normFromZero_partitionElement_sq (W := A.toEquivariantModel) hBLoc
    have hInnerPairBoxWithDBoxB := inner_box_left_of_compatible (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) (a₂ ⊞₂ partitionValue A.toEquivariantModel D) (partitionValue A.toEquivariantModel B')
    have hInnerPairBoxWithASecondD := inner_box_left_of_compatible (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) a₂ (partitionValue A.toEquivariantModel D)
    have hInnerDWithASecondPair := inner_box_left_of_compatible (partitionValue A.toEquivariantModel D) a₂ (partitionValue A.toEquivariantModel (pair2 B' D))
    have hInnerBWithASecondPair := inner_box_left_of_compatible (partitionValue A.toEquivariantModel B') a₂ (partitionValue A.toEquivariantModel (pair2 B' D))
    have hGramASecondBoxPairSelf := AuxiliaryTheory.MetricCone.MetricCone2.gram_box_self_right a₂ (partitionValue A.toEquivariantModel (pair2 B' D))
    have c1 := inner_comm ((a₂ ⊞₂ partitionValue A.toEquivariantModel D) ⊞₂ partitionValue A.toEquivariantModel B') (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D))
    have c2 := inner_comm (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) a₂
    have hInnerCommASecondPairBoxD := inner_comm (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) (partitionValue A.toEquivariantModel D)
    have hInnerCommASecondPairBoxB := inner_comm (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) (partitionValue A.toEquivariantModel B')
    have hInnerCommASecondDBoxB := inner_comm (a₂ ⊞₂ partitionValue A.toEquivariantModel D) (partitionValue A.toEquivariantModel B')
    have hInnerCommADBoxB := inner_comm (a ⊞₂ partitionValue A.toEquivariantModel D) (partitionValue A.toEquivariantModel B')
    have hInnerCommASecondD := inner_comm a₂ (partitionValue A.toEquivariantModel D)
    nlinarith
  have hDistASecondBoxDB : dist ((a₂ ⊞₂ partitionValue A.toEquivariantModel D) ⊞₂ partitionValue A.toEquivariantModel B')
      (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) ≤ Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hk)
  have hDistABoxDB : dist ((a ⊞₂ partitionValue A.toEquivariantModel D) ⊞₂ partitionValue A.toEquivariantModel B')
      ((a₂ ⊞₂ partitionValue A.toEquivariantModel D) ⊞₂ partitionValue A.toEquivariantModel B') ≤ e := by
    have := dist_box_eq_of_compatible (a ⊞₂ partitionValue A.toEquivariantModel D) (partitionValue A.toEquivariantModel B') (a₂ ⊞₂ partitionValue A.toEquivariantModel D)
      (partitionValue A.toEquivariantModel B')
    rw [dist_self, add_zero] at this
    exact this.trans hd
  have huv : dist ((a ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel D)
      (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) ≤ e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [← hu1]; exact (dist_triangle _ _ _).trans (add_le_add hDistABoxDB hDistASecondBoxDB)
  have hP1 : stabilizerProj (pair2 B' Z) ((a ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel D) =
      a ⊞₂ partitionValue A.toEquivariantModel B' := by
    rw [box_comm, proj_box_eq_of_indep hI1.symm (factors_through_self _) hPartitionDPolar hPartitionDFixed fx, TowerApproximation.stabilizer_proj_eq_of_fixed fx]
  have hP2 : stabilizerProj (pair2 B' Z) (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D)) =
      partitionValue A.toEquivariantModel B' ⊞₂ stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD) := by
    rw [hBoxASecondPairEq, box_comm, pair_proj_box_of_indep hI2 (snd_factors_through_pair _ _) hPartitionBPolar hPartitionBFixed hFixedBoxA2]
  have g1 : dist (a ⊞₂ partitionValue A.toEquivariantModel B')
      (partitionValue A.toEquivariantModel B' ⊞₂ stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := TowerApproximation.dist_proj_le2 (pair2 B' Z) ((a ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel D)
      (a₂ ⊞₂ partitionValue A.toEquivariantModel (pair2 B' D))
    rw [hP1, hP2] at this
    exact this.trans huv
  have hProjZBoxBProjEq : stabilizerProj Z (partitionValue A.toEquivariantModel B' ⊞₂ stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD)) =
      stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD) := by
    rw [proj_box_eq_of_indep hIndepZ2 (factors_through_self Z) hPartitionBPolar hPartitionBFixed (TowerApproximation.fixed_proj Z _),
      TowerApproximation.stabilizer_proj_eq_of_fixed (TowerApproximation.fixed_proj Z _)]
  have g2 : dist (stabilizerProj Z (a ⊞₂ partitionValue A.toEquivariantModel B')) (stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := TowerApproximation.dist_proj_le2 Z (a ⊞₂ partitionValue A.toEquivariantModel B')
      (partitionValue A.toEquivariantModel B' ⊞₂ stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD))
    rw [hProjZBoxBProjEq] at this
    exact this.trans g1
  rw [box_comm (stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD)) (partitionValue A.toEquivariantModel B')]
  refine ⟨g1, g2, ?_⟩
  have h5 : dist (partitionValue A.toEquivariantModel B' ⊞₂ stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD))
      (stabilizerProj Z (a ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel B') ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [box_comm (partitionValue A.toEquivariantModel B')]
    have := dist_box_eq_of_compatible (stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD)) (partitionValue A.toEquivariantModel B')
      (stabilizerProj Z (a ⊞₂ partitionValue A.toEquivariantModel B')) (partitionValue A.toEquivariantModel B')
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact g2)
  have hTriangleBoxAB := dist_triangle (a ⊞₂ partitionValue A.toEquivariantModel B')
    (partitionValue A.toEquivariantModel B' ⊞₂ stabilizerProj Z (a₂ ⊞₂ partitionValue A.toEquivariantModel shiftedD))
    (stabilizerProj Z (a ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel B')
  linarith

end ZetaTheory.SelectedCoordinatePairs
