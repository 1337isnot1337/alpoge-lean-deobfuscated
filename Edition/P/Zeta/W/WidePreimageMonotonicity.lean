/- Reading edition
Defines scaling of lift data by a constant at most one, evaluates wide preimages, and
proves the asymptotic monotonicity of wide preimages under cardinality and logarithmic
modulus bounds.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.W.WeightedRationalApproximantSums
public import P.ZeroEstimates.P.PathScalingAndGridBoundedBoxSums
public import P.ZeroEstimates.W.WeightedConeSumIdentities
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ModulusBounds3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

private theorem segment_coefficient_le_one2 (β : ℝ) (r : ℕ) (l : Fin (segmentDegree β r + 1)) : levelFraction β r l ≤ 1 := by
  unfold levelFraction shiftedLevelCount
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private def scaleFamily {sc : InfiniteDepthScaling} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc Q a) (c : ℝ≥0)
    (hc : c ≤ 1) : w.VanishingWeights sc Q (fun m μ => c * a m μ) where
  Y X := c • J.Y X
  eqv := (StructuralData.smul c J.toRationalApproximantFamily.toStructuralData).eqv
  mean := (StructuralData.smul c J.toRationalApproximantFamily.toStructuralData).mean
  fix := (StructuralData.smul c J.toRationalApproximantFamily.toStructuralData).fix
  approx X hX := w.pathApproximation_smul (J.approx X hX) hc (by linarith [sc.hundred_le_T, sc.threshold_le_half])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [ArithmeticModel.reduce_smul, w.cone_smul_profile P J.toBoundedStep c hE.1, MetricCone.dist_smul_smul]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  toBoundedStep := J.toBoundedStep.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [h0, mul_zero])
  hat := J.hat
  qCondition := J.qCondition

private theorem widePreimage_eval {sc : InfiniteDepthScaling} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ}
    [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc Q (st α))
    (X : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (hX : Uniform2 X) :
    (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X =
      (StructuralData.stack fun x : GridParameters Φ β r =>
        (scaleFamily (J x.1) (levelFraction β r x.2) (segment_coefficient_le_one2 β r x.2)).toRationalApproximantFamily.toStructuralData).Y X := by
  classical
  have hXSlice : ∀ x : GridParameters Φ β r, Uniform2 fun o => X o x := fun x => nondegenerate_component3 (X := fun x o => X o x) hX x
  have hind : mutuallyIndep fun (x : GridParameters Φ β r) (o : SampleDomain) => X o x := (nondegenerate_family_iff.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hind
    (x := fun x : GridParameters Φ β r => levelFraction β r x.2 • (J x.1).Y fun o => X o x) fun x =>
      ⟨polar_of_firstMoment_eq_zero ((scaleFamily (J x.1) (levelFraction β r x.2) (segment_coefficient_le_one2 β r x.2)).mean _ (hXSlice x)),
        (scaleFamily (J x.1) (levelFraction β r x.2) (segment_coefficient_le_one2 β r x.2)).fix _ (hXSlice x)⟩
  show coneSum Finset.univ (fun l => levelFraction β r l • coneSum Finset.univ fun α => (J α).Y fun o => X o (α, l)) =
    coneSum Finset.univ fun x : GridParameters Φ β r => levelFraction β r x.2 • (J x.1).Y fun o => X o x
  rw [boxSum_prod hK _ hmem]
  simp only [smul_boxSum]

theorem asympMonotone_widePreimage {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}
    {Q : ℕ} [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc Q (st α))
    (hM : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {S : ℝ} (hS : Fintype.card (GridParameters Φ β r) * Real.log Q ≤ S) :
    AsympMonotone (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) S 8
      (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
  classical
  have hS' : ∑ _x : GridParameters Φ β r, Real.log ((fun _ : GridParameters Φ β r => Q) _x) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hS
  have hApprox := PrimePowerApproximation.asympMonotone_stack hT hM (Q := fun _ : GridParameters Φ β r => Q) (fun _ => hLogQBound4)
    (fun x : GridParameters Φ β r => scaleFamily (J x.1) (levelFraction β r x.2) (segment_coefficient_le_one2 β r x.2)) hS'
  intro X X' hX hX' τ hTauFirst hτ1 hpr
  rw [widePreimage_eval J X hX, widePreimage_eval J X' hX']
  exact hApprox X X' hX hX' τ hTauFirst hτ1 hpr

end ZetaTheory.SieveParams.ModulusBounds3
