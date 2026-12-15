/- Reading edition
Shows that the box sum of two families with weights s and t approximates the family with
weight s + t, then combines this with lower and residual estimates to bound the full split
by twice the low digit sum.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.AdditivityOfApproximants
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem add_families_controlledApprox {s t u : ℕ → ℝ → ℝ≥0} (hu : s + t = u) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (Js : w.VanishingWeights sc Q s) (hWeightsT : w.VanishingWeights sc Q t)
    (matrixWitness : w.VanishingWeights sc Q u) (hWeightsHalfU : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • u)) (hWeightsHalfUS : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (u + s)))
    (hWeightsHalfSum : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (u + t)))
    {choiceFamily : CellStableFamily w sc q s} {hValidT : CellStableFamily w sc q t} {familyU : CellStableFamily w sc q u}
    {halfApprox2 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • u)} {halfSumApprox : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (u + s))}
    {hMax3 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (u + t))} (hs : CellApproximationBounds choiceFamily) (ht : CellApproximationBounds hValidT) (hu' : CellApproximationBounds familyU)
    (h0 : CellApproximationBounds halfApprox2) (h1 : CellApproximationBounds halfSumApprox) (h2 : CellApproximationBounds hMax3) :
    ControlledApprox (add choiceFamily.toStructuralData hValidT.toStructuralData) familyU.toStructuralData (lowDigitSum sc 2) := by
  subst hu
  exact ZetaTheory.PrimePowerApproximation.add_approx_sum_of_approximants hQ hLogQBound4 hT Js hWeightsT matrixWitness hWeightsHalfU h0 hWeightsHalfUS h1 hWeightsHalfSum h2 hs ht hu'

theorem full_split_dist_le_two_lowDigitSum (hT : isAdmissible2 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (hAVanish : w.VanishingWeights sc Q a) (hMinVanish : w.VanishingWeights sc Q (fun m μ => min (a m μ) θ)) (hWeightsSub2 : w.VanishingWeights sc Q (fun m μ => a m μ - θ))
    (hWeightsHalf : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • a)) (hWeightsLower : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (hWeightsAux : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    {ζ : CellStableFamily w sc q a} {hLower7 : CellStableFamily w sc q (fun m μ => min (a m μ) θ)} {residualFamily : CellStableFamily w sc q (fun m μ => a m μ - θ)}
    {hFamilyLeft : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • a)} {hFamilyRight : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {hFamilyAux3 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))} (hζ : CellApproximationBounds ζ) (hLowerApprox2 : CellApproximationBounds hLower7) (hResidualFamily : CellApproximationBounds residualFamily)
    (hFamilyBound4 : CellApproximationBounds hFamilyLeft) (hFamilyBoundAux : CellApproximationBounds hFamilyRight) (hFamilyProps : CellApproximationBounds hFamilyAux3)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • partitionValue w.A.toEquivariantModel X')
      (hLower7.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • partitionValue w.A.toEquivariantModel X' ⊞₂ residualFamily.Y (fun o => Z o + ((X' o).val : ZMod q))) ≤ 2 * lowDigitSum sc 2 := by
  classical
  set W := w.A.toEquivariantModel with hW
  have hZNondegenerate : Uniform2 Z := Locality.nondegenerate_fst_of_pair hIndep
  have hX' : Uniform2 X' := Locality.nondegenerate_snd_of_pair hIndep
  have hIndepZXPrime : Indep Z X' := ((nondegenerate_pair_iff).1 hIndep).2.2
  obtain ⟨hShearIndep, hDX⟩ := Indep.shearMatrix hZNondegenerate hIndepZXPrime (fun x : ZMod q' => Equiv.addRight (((x.val : ℕ)) : ZMod q))
  simp only [Equiv.coe_addRight] at hShearIndep hDX
  set D : SampleDomain → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hsum : (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
    funext m μ
    simp only [Pi.add_apply]
    rw [add_comm]
    exact tsub_add_min
  have hN := add_families_controlledApprox hsum hQ hLogQBound4 hT hMinVanish hWeightsSub2 hAVanish hWeightsHalf hWeightsLower hWeightsAux hLowerApprox2 hResidualFamily hζ hFamilyBound4 hFamilyBoundAux hFamilyProps D hShearIndep
  change dist (hLower7.Y D ⊞₂ residualFamily.Y D) (ζ.Y D) ≤ lowDigitSum sc 2 at hN
  have mF : (θ • partitionValue W X').mean2 = 0 := ZetaTheory.StructuralData.scaledPartition_mean_zero θ X' hX'
  have hScaledPartitionProp : InFixedPolar (θ • partitionValue W X') := polar_of_firstMoment_eq_zero mF
  have hScaledFixedByXPrime : Invariant2 X' (θ • partitionValue W X') := EquivariantPartitions.fixed_smul (partitionElement_fixedByStabilizer hX'.1) θ
  have hYFixedByD : Invariant2 D (hLower7.Y D) := hLower7.fix D hShearIndep
  have fr : Invariant2 D (residualFamily.Y D) := residualFamily.fix D hShearIndep
  have hreg := (dist_box_and_assoc_of_indep (W := W) hDX.symm hScaledPartitionProp hScaledFixedByXPrime hYFixedByD fr).2
  have e1 : hLower7.Y D ⊞₂ θ • partitionValue W X' ⊞₂ residualFamily.Y D = (hLower7.Y D ⊞₂ residualFamily.Y D) ⊞₂ θ • partitionValue W X' := by
    rw [box_comm (hLower7.Y D ⊞₂ residualFamily.Y D), hreg, box_comm (θ • partitionValue W X') (hLower7.Y D)]
  rw [e1]
  have hTNonneg : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : 0 ≤ lowDigitSum sc 2 := Real.rpow_nonneg hTNonneg _
  calc _ ≤ dist (ζ.Y D) (hLower7.Y D ⊞₂ residualFamily.Y D) := EquivariantPartitions.dist_box_le_left _ _ _
    _ ≤ lowDigitSum sc 2 := by rw [dist_comm]; exact hN
    _ ≤ 2 * lowDigitSum sc 2 := by linarith

end ZetaTheory.PrimePowerApproximation.ProductInterpolation
