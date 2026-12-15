/- Reading edition
Splits a nondegenerate pair of product variables into componentwise nondegeneracy and
mutual independence. Shows that restricting a stack of approximants to smaller moduli
approximates the corresponding stack within L2√|σ|.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PartitionElementBracketCalculus
public import P.Zeta.S.StackedLiftsApproximateApproximants
public import P.Zeta.M.ModulusChangeForApproximants
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescentPart2
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem nondegenerate_pair_factorwise {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)]
    {A : SampleDomain → ∀ α, Γ α} {X : SampleDomain → ∀ α, Δ α} (h : Uniform2 (pair2 A X)) :
    (∀ α, Uniform2 fun o => (A o α, X o α)) ∧ mutuallyIndep fun α o => (A o α, X o α) := by
  have hu : Uniform2 (fun o (α : σ) => (A o α, X o α)) :=
    TransferCertificate.nondegenerate_comp_balanced (f := fun p α => (p.1 α, p.2 α))
      (TransferCertificate.uniform_fibers_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact nondegenerate_family_iff.1 hu

theorem restrict_stack_change_modulus {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.VanishingWeights sc (Q α) (a α))
    {ζ : ∀ α, CellStableFamily w sc (q α) (a α)} {ζ' : ∀ α, CellStableFamily w sc (q' α) (a α)} (hζ : ∀ α, CellApproximationBounds (ζ α))
    (hζ' : ∀ α, CellApproximationBounds (ζ' α)) :
    ControlledApprox (restrict2 1 q' (StructuralData.stack fun α => (ζ α).toStructuralData)) (StructuralData.stack fun α => (ζ' α).toStructuralData)
      (lowDigitSum sc 2 * √(Fintype.card σ)) := by
  intro X hX
  obtain ⟨A, hA, hIndepAX⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) hX.1
  have hPairXANondegenerate : Uniform2 (pair2 X A) := nondegenerate_pair_iff.2 ⟨hX, hA, hIndepAX.symm⟩
  have hPairAXNondegenerate : Uniform2 (pair2 A X) := nondegenerate_pair_iff.2 ⟨hA, hX, hIndepAX⟩
  obtain ⟨hcu, hci⟩ := nondegenerate_pair_factorwise hPairAXNondegenerate
  have hXs := (nondegenerate_family_iff (E := fun α o => X o α)).1 hX
  have hAs := (nondegenerate_family_iff (E := fun α o => A o α)).1 hA
  have hStackFixedByX : Invariant2 X ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X) := (StructuralData.stack fun α => (ζ' α).toStructuralData).fix X hX
  have hStackInFixedPolar : InFixedPolar ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X) := polar_of_firstMoment_eq_zero ((StructuralData.stack fun α => (ζ' α).toStructuralData).mean X hX)
  have hStackAddPartitionEq : stabilizerProj X ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A) =
      (StructuralData.stack fun α => (ζ' α).toStructuralData).Y X :=
    ZetaTheory.SelectedCoordinatePairs.proj_add_smul_partition w.A.toEquivariantModel hX.1 hA.1 hIndepAX.symm hStackInFixedPolar hStackFixedByX 1
  show dist ((push (swapLiftModulusFamily 1 q' (StructuralData.stack fun α => (ζ α).toStructuralData))).Y X) _ ≤ _
  rw [push_apply_of_nondegenerate_pair _ X A hPairXANondegenerate, ← hStackAddPartitionEq]
  refine (ForwardStep.dist_stabilizerProj_le X _ _).trans ?_
  show dist (StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) (fun o => liftAdd (A o) (X o)) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A)
    (StructuralData.lowerProfile (fun α => (ζ' α).toStructuralData) X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A) ≤ _
  have hF : partitionValue w.A.toEquivariantModel A = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel fun o => A o α :=
    (finset_box_sum_partition_eq_joint w.A hAs.2 fun α => (hAs.1 α).1).symm
  rw [one_smul, hF]
  set coordPair : ∀ α, SampleDomain → ZMod (q α) × ZMod (q' α) := fun α o => (A o α, X o α) with hLocalConditions
  set x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => A o α + ((X o α).val : ZMod (q α))) with hx
  set x' : σ → w.A.M.F := fun α => (ζ' α).Y fun o => X o α with hx'
  set f : σ → w.A.M.F := fun α => partitionValue w.A.toEquivariantModel fun o => A o α with hf
  have hCombinedBoxSumEq : StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) (fun o => liftAdd (A o) (X o)) = coneSum Finset.univ x := by
    unfold StructuralData.lowerProfile
    refine congrArg _ (funext fun α => ?_)
    show (ζ α).Y _ = _
    congr 1
  have hXboxSumEq : StructuralData.lowerProfile (fun α => (ζ' α).toStructuralData) X = coneSum Finset.univ x' := rfl
  rw [hCombinedBoxSumEq, hXboxSumEq]
  have hmem : ∀ α, x α ∈ stabilizerSlice w.A (coordPair α) ∧ x' α ∈ stabilizerSlice w.A (coordPair α) ∧
      f α ∈ stabilizerSlice w.A (coordPair α) := by
    intro α
    have hACoordNondegenerate : Uniform2 fun o => A o α := hAs.1 α
    have hXCoordNondegenerate : Uniform2 fun o => X o α := hXs.1 α
    have hind : Indep (fun o => A o α) (lift2 fun o => X o α) :=
      ((nondegenerate_pair_iff (E := fun o => A o α) (E' := fun o => X o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lift2, h])
    have hS2 : (fun o => A o α + ((X o α).val : ZMod (q α))) = shift2 (fun o => A o α) (lift2 fun o => X o α) := by
      funext o
      simp [shift2, lift2]
    have hCoordSumNondegenerate : Uniform2 (fun o => A o α + ((X o α).val : ZMod (q α))) := by
      rw [hS2]
      exact AuxiliaryTheory.PrimeCoordinates.ImportedChain.nondegenerate_shift_of_indep hACoordNondegenerate hind
    have hCoordSumDetermined : determinedBy (fun o => A o α + ((X o α).val : ZMod (q α))) (coordPair α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [h1, h2]
    refine ⟨⟨((ζ α).fix _ hCoordSumNondegenerate).mono hCoordSumDetermined, (ζ α).mean _ hCoordSumNondegenerate⟩,
      ⟨((ζ' α).fix _ hXCoordNondegenerate).mono fun o o' h => (Prod.mk.inj h).2, (ζ' α).mean _ hXCoordNondegenerate⟩,
      ⟨(partitionElement_fixedByStabilizer hACoordNondegenerate.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using StructuralData.scaledPartition_mean_zero (w := w) (1 : ℝ≥0) _ hACoordNondegenerate
  have hxf : ∀ α, x α ⊞₂ f α ∈ stabilizerSlice w.A (coordPair α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hAddMem : ∀ α, x' α ⊞₂ f α ∈ stabilizerSlice w.A (coordPair α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (dist_sq_and_box_sum_of_mutually_indep w.A hci hxf hAddMem).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ lowDigitSum sc 2 := fun α =>
    dist_coarsen_modulus_le (hq α) (hQ α) (hLogQBound4 α) hT (_J α) (hζ α) (hζ' α) (hcu α)
  have hOneLeT : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hLowDigitSumNonneg : 0 ≤ lowDigitSum sc 2 := by
    unfold lowDigitSum
    exact Real.rpow_nonneg hTPos.le _
  have hBoxSumDistSqLe : dist (coneSum Finset.univ fun α => x α ⊞₂ f α) (coneSum Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (lowDigitSum sc 2 * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (lowDigitSum sc 2) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (lowDigitSum sc 2) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt hBoxSumDistSqLe
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

end ZetaTheory.PrimePowerApproximation
