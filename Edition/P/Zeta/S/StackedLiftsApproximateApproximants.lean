/- Reading edition
Splits a nondegenerate pair of product variables into nondegenerate components that are
mutually independent. Uses this to show that the restricted stack of lifted families
approximates the stack of approximants within L1√|σ|.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PartitionElementBracketCalculus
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

theorem nondegenerate_pair_components2 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)]
    {A : SampleDomain → ∀ α, Γ α} {X : SampleDomain → ∀ α, Δ α} (h : Uniform2 (pair2 A X)) :
    (∀ α, Uniform2 fun o => (A o α, X o α)) ∧ mutuallyIndep fun α o => (A o α, X o α) := by
  have hu : Uniform2 (fun o (α : σ) => (A o α, X o α)) :=
    TransferCertificate.nondegenerate_comp_balanced (f := fun p α => (p.1 α, p.2 α))
      (TransferCertificate.uniform_fibers_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact nondegenerate_family_iff.1 hu

theorem restrict_stack_approx {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (hLogQBound4 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ α, w.VanishingWeights sc (Qs α) (as α)) {ζ : ∀ α, CellStableFamily w sc (qs α) (as α)} (hζ : ∀ α, CellApproximationBounds (ζ α)) :
    ControlledApprox (restrict2 1 qs (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (StructuralData.stack fun α => (ζ α).toStructuralData)
      (lowDigitSum sc 1 * √(Fintype.card σ)) := by
  intro X hX
  obtain ⟨A, hA, hASpec⟩ := exists_nondegenerate_indep (∀ α, ZMod (Qs α)) hX.1
  have hPairXANondegenerate : Uniform2 (pair2 X A) := nondegenerate_pair_iff.2 ⟨hX, hA, hASpec.symm⟩
  have hPairAXNondegenerate : Uniform2 (pair2 A X) := nondegenerate_pair_iff.2 ⟨hA, hX, hASpec⟩
  obtain ⟨hcu, hci⟩ := nondegenerate_pair_components2 hPairAXNondegenerate
  have hXs := (nondegenerate_family_iff (E := fun α o => X o α)).1 hX
  have hAs := (nondegenerate_family_iff (E := fun α o => A o α)).1 hA
  have hFixed : Invariant2 X ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) := (StructuralData.stack fun α => (ζ α).toStructuralData).fix X hX
  have hInPolar : InFixedPolar ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) := polar_of_firstMoment_eq_zero ((StructuralData.stack fun α => (ζ α).toStructuralData).mean X hX)
  have hReduceEq : stabilizerProj X ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A) =
      (StructuralData.stack fun α => (ζ α).toStructuralData).Y X :=
    ZetaTheory.SelectedCoordinatePairs.proj_add_smul_partition w.A.toEquivariantModel hX.1 hA.1 hASpec.symm hInPolar hFixed 1
  show dist ((push (swapLiftModulusFamily 1 qs (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))).Y X) _ ≤ _
  rw [push_apply_of_nondegenerate_pair _ X A hPairXANondegenerate, ← hReduceEq]
  refine (ForwardStep.dist_stabilizerProj_le X _ _).trans ?_
  show dist (StructuralData.lowerProfile (fun α => (J α).toRationalApproximantFamily.toStructuralData) (fun o => liftAdd (A o) (X o)) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A)
    (StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A) ≤ _
  have hF : partitionValue w.A.toEquivariantModel A = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel fun o => A o α :=
    (finset_box_sum_partition_eq_joint w.A hAs.2 fun α => (hAs.1 α).1).symm
  rw [one_smul, hF]
  set pairedVars : ∀ α, SampleDomain → ZMod (Qs α) × ZMod (qs α) := fun α o => (A o α, X o α) with hLocalConditions
  set x : σ → w.A.M.F := fun α => (J α).Y (shift2 (fun o => A o α) (lift2 fun o => X o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => X o α with hx'
  set f : σ → w.A.M.F := fun α => partitionValue w.A.toEquivariantModel fun o => A o α with hf
  have hS : ∀ α, (fun o => liftAdd (A o) (X o) α) = shift2 (fun o => A o α) (lift2 fun o => X o α) := by
    intro α
    funext o
    simp [liftAdd, shift2, lift2]
  have hSumEq : StructuralData.lowerProfile (fun α => (J α).toRationalApproximantFamily.toStructuralData) (fun o => liftAdd (A o) (X o)) = coneSum Finset.univ x := by
    unfold StructuralData.lowerProfile
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have hSumEqAlt : StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) X = coneSum Finset.univ x' := rfl
  rw [hSumEq, hSumEqAlt]
  have hmem : ∀ α, x α ∈ stabilizerSlice w.A (pairedVars α) ∧ x' α ∈ stabilizerSlice w.A (pairedVars α) ∧
      f α ∈ stabilizerSlice w.A (pairedVars α) := by
    intro α
    have hACoordNondegenerate : Uniform2 fun o => A o α := hAs.1 α
    have hXCoordNondegenerate : Uniform2 fun o => X o α := hXs.1 α
    have hind : Indep (fun o => A o α) (lift2 fun o => X o α) :=
      ((nondegenerate_pair_iff (E := fun o => A o α) (E' := fun o => X o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lift2, h])
    have hNondeg : Uniform2 (shift2 (fun o => A o α) (lift2 fun o => X o α)) := AuxiliaryTheory.PrimeCoordinates.ImportedChain.nondegenerate_shift_of_indep hACoordNondegenerate hind
    have hDetermined : determinedBy (shift2 (fun o => A o α) (lift2 fun o => X o α)) (pairedVars α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [shift2, lift2]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ hNondeg).mono hDetermined, (J α).mean _ hNondeg⟩,
      ⟨((ζ α).fix _ hXCoordNondegenerate).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ hXCoordNondegenerate⟩,
      ⟨(partitionElement_fixedByStabilizer hACoordNondegenerate.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using StructuralData.scaledPartition_mean_zero (w := w) (1 : ℝ≥0) _ hACoordNondegenerate
  have hxf : ∀ α, x α ⊞₂ f α ∈ stabilizerSlice w.A (pairedVars α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hAddMem : ∀ α, x' α ⊞₂ f α ∈ stabilizerSlice w.A (pairedVars α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (dist_sq_and_box_sum_of_mutually_indep w.A hci hxf hAddMem).1
  have hOneLeT : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hRootLeHalf : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h3 := Real.sq_sqrt hTPos.le
    have h2 : (2 : ℝ) ≤ √sc.T := by nlinarith [Real.sqrt_nonneg sc.T, sc.hundred_le_T]
    nlinarith [Real.sqrt_nonneg sc.T]
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Qs α) (hQ α) ((hLogQBound4 α).trans hRootLeHalf) (J α) (fun o => A o α) (fun o => X o α) (hcu α)
  have hT : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos2 : 0 < sc.T := by linarith
  have hBoxSumDistSqLe : dist (coneSum Finset.univ fun α => x α ⊞₂ f α) (coneSum Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hDistLe : dist (coneSum Finset.univ fun α => x α ⊞₂ f α) (coneSum Finset.univ fun α => x' α ⊞₂ f α) ≤
      1 / sc.T * √(Fintype.card σ) := by
    have h := Real.sqrt_le_sqrt hBoxSumDistSqLe
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have hInvTLe : 1 / sc.T ≤ lowDigitSum sc 1 := by
    unfold lowDigitSum
    have h1 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [one_div]
    exact h1
  exact hDistLe.trans (mul_le_mul_of_nonneg_right hInvTLe (Real.sqrt_nonneg _))

end ZetaTheory.PrimePowerApproximation
