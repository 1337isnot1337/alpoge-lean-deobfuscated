/- Reading edition
Shows that nondegenerate pairs split into nondegenerate independent components, bounds
distances between projected lower profiles by √|σ|/T, and deduces a controlled
approximation of the opposite cell by the sheared family.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.S.ShearCompatibleRecoupling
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

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.TransferCertificate

theorem nondegenerate_pair_components_indep {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : SampleDomain → ∀ α, Γ α} {X : SampleDomain → ∀ α, Δ α} (h : Uniform2 (pair2 A X)) :
    (∀ α, Uniform2 fun o => (A o α, X o α)) ∧ mutuallyIndep fun α o => (A o α, X o α) := by
  have hu : Uniform2 (fun o (α : σ) => (A o α, X o α)) :=
    TransferCertificate.nondegenerate_comp_balanced (f := fun p α => (p.1 α, p.2 α))
      (TransferCertificate.uniform_fibers_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact nondegenerate_family_iff.1 hu

theorem lower_profile_dist_le_sqrt_card {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (hQ : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α) (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T / 2)
    (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (ζ : ∀ α, CellStableFamily w sc (N α) (st α))
    {B : SampleDomain → ∀ α, ZMod (Q α)} {W : SampleDomain → ∀ α, ZMod (N α)} (hNondegBW : Uniform2 (pair2 B W)) :
    dist (StructuralData.lowerProfile (fun α => (J α).toRationalApproximantFamily.toStructuralData) (fun o => liftAdd (B o) (W o)) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B)
      (StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) W ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B) ≤
      1 / sc.T * √(Fintype.card σ) := by
  obtain ⟨hcu, hci⟩ := nondegenerate_pair_components_indep hNondegBW
  have hB : Uniform2 B := (nondegenerate_pair_iff.1 hNondegBW).1
  have hW : Uniform2 W := (nondegenerate_pair_iff.1 hNondegBW).2.1
  have hWs := (nondegenerate_family_iff (E := fun α o => W o α)).1 hW
  have hBs := (nondegenerate_family_iff (E := fun α o => B o α)).1 hB
  have hF : partitionValue w.A.toEquivariantModel B = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel fun o => B o α :=
    (finset_box_sum_partition_eq_joint w.A hBs.2 fun α => (hBs.1 α).1).symm
  rw [one_smul, hF]
  set pairMap : ∀ α, SampleDomain → ZMod (Q α) × ZMod (N α) := fun α o => (B o α, W o α) with hXsAux
  set x : σ → w.A.M.F := fun α => (J α).Y (shift2 (fun o => B o α) (lift2 fun o => W o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => W o α with hx'
  set f : σ → w.A.M.F := fun α => partitionValue w.A.toEquivariantModel fun o => B o α with hf
  have hS : ∀ α, (fun o => liftAdd (B o) (W o) α) = shift2 (fun o => B o α) (lift2 fun o => W o α) := by
    intro α
    funext o
    simp [liftAdd, shift2, lift2]
  have hGradedEqBoxSum : StructuralData.lowerProfile (fun α => (J α).toRationalApproximantFamily.toStructuralData) (fun o => liftAdd (B o) (W o)) = coneSum Finset.univ x := by
    unfold StructuralData.lowerProfile
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have hDataZ : StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) W = coneSum Finset.univ x' := rfl
  rw [hGradedEqBoxSum, hDataZ]
  have hmem : ∀ α, x α ∈ stabilizerSlice w.A (pairMap α) ∧ x' α ∈ stabilizerSlice w.A (pairMap α) ∧
      f α ∈ stabilizerSlice w.A (pairMap α) := by
    intro α
    have hBNondegenerate : Uniform2 fun o => B o α := hBs.1 α
    have hWNondegenerate : Uniform2 fun o => W o α := hWs.1 α
    have hind : Indep (fun o => B o α) (lift2 fun o => W o α) :=
      ((nondegenerate_pair_iff (E := fun o => B o α) (E' := fun o => W o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lift2, h])
    have hShiftNondegenerate : Uniform2 (shift2 (fun o => B o α) (lift2 fun o => W o α)) := AuxiliaryTheory.PrimeCoordinates.ImportedChain.nondegenerate_shift_of_indep hBNondegenerate hind
    have hShiftFactorsThroughPair : determinedBy (shift2 (fun o => B o α) (lift2 fun o => W o α)) (pairMap α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [shift2, lift2]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ hShiftNondegenerate).mono hShiftFactorsThroughPair, (J α).mean _ hShiftNondegenerate⟩,
      ⟨((ζ α).fix _ hWNondegenerate).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ hWNondegenerate⟩,
      ⟨(partitionElement_fixedByStabilizer hBNondegenerate.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using StructuralData.scaledPartition_mean_zero (w := w) (1 : ℝ≥0) _ hBNondegenerate
  have hxf : ∀ α, x α ⊞₂ f α ∈ stabilizerSlice w.A (pairMap α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hAddMem : ∀ α, x' α ⊞₂ f α ∈ stabilizerSlice w.A (pairMap α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (dist_sq_and_box_sum_of_mutually_indep w.A hci hxf hAddMem).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Q α) (hQ α) (hLogQBound4 α) (J α) (fun o => B o α) (fun o => W o α) (hcu α)
  have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hBoxSumDistSqLe : dist (coneSum Finset.univ fun α => x α ⊞₂ f α) (coneSum Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt hBoxSumDistSqLe
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

theorem opposite_cell_controlled_approx (hS : BandApproximantExists) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, CellStableFamily w sc (N α) (st α)) (denominator3 : ℝ), 2 ≤ denominator3 →
      scaleGap e N (|u| * denominator3) 1 →
      TransferCertificate.ControlledApprox (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N) (shearedFamily e (fun α => (ζ α).toStructuralData) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log denominator3 / denominator3) + 10 / sc.T)) := by
  refine ⟨10, ?_⟩
  intro w sc g _ _ Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet J u _ ζ denominator3 hShearInput hGapLe Z hDataZ
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTPos4 : 0 < sc.T := by linarith
  have hNTenLeQ : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α := hLevelSet.alphaProductBound
  have hNEightLeQ : ∀ α, (N α : ℝ) * sc.T ^ 8 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (Nat.cast_nonneg _)) (hNTenLeQ α)
  have hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T / 2 := fun α => (hLevelSet.hLogQLe6 α).trans (by linarith)
  obtain ⟨B', hB', hBPrimeRel⟩ := exists_nondegenerate_indep (∀ α, ZMod (Q α)) hDataZ.1
  have hPairNondeg : Uniform2 (pair2 B' Z) := nondegenerate_pair_iff.2 ⟨hB', hDataZ, hBPrimeRel⟩
  obtain ⟨B, hNondegBW, hrel, hShearRel⟩ := ShearRecoupling.exists_shear_compatible_box w e u hShearInput hT hGapLe hNEightLeQ B' Z hPairNondeg
  have hB : Uniform2 B := (nondegenerate_pair_iff.1 hNondegBW).1
  have hIndepZB : Indep Z B :=
    ((nondegenerate_pair_iff.1 hNondegBW).2.2.mono (fun o o' h => h) (fun o o' h => (e.shearMatrix u).injective h)).symm
  have hcell : (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z =
      stabilizerProj Z (StructuralData.lowerProfile (fun α => (J α).toRationalApproximantFamily.toStructuralData) (fun o => liftAdd (B o) (e.shearMatrix u (Z o))) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B') := by
    rw [gradedComponent, StructuralData.proj_Y_eq _ B' Z hPairNondeg]
    have hShearEq : (fun o => e.shearMatrix u (liftAdd (B' o) (Z o))) = fun o => liftAdd (B o) (e.shearMatrix u (Z o)) :=
      funext hrel
    show stabilizerProj Z (StructuralData.lowerProfile (fun α => (J α).toRationalApproximantFamily.toStructuralData) (fun o => e.shearMatrix u (liftAdd (B' o) (Z o))) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => B' o) = _
    rw [hShearEq]
  have hInFixedPolar : InFixedPolar ((shearedFamily e (fun α => (ζ α).toStructuralData) u).Y Z) :=
    polar_of_firstMoment_eq_zero ((shearedFamily e (fun α => (ζ α).toStructuralData) u).mean Z hDataZ)
  have hZSumRel : stabilizerProj Z (StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) (fun o => e.shearMatrix u (Z o)) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B) = StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) (fun o => e.shearMatrix u (Z o)) :=
    ZetaTheory.SelectedCoordinatePairs.proj_add_smul_partition w.A.toEquivariantModel hDataZ.1 hB.1 hIndepZB hInFixedPolar ((shearedFamily e (fun α => (ζ α).toStructuralData) u).fix Z hDataZ) 1
  show dist ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ((shearedFamily e (fun α => (ζ α).toStructuralData) u).Y Z) ≤ _
  rw [hcell]
  change dist _ (StructuralData.lowerProfile (fun α => (ζ α).toStructuralData) (fun o => e.shearMatrix u (Z o))) ≤ _
  rw [← hZSumRel]
  refine (ForwardStep.dist_stabilizerProj_le Z _ _).trans ?_
  have h1 : ∀ P : w.A.M.F, dist (P ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B') (P ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B) ≤
      dist (partitionValue w.A.toEquivariantModel B') (partitionValue w.A.toEquivariantModel B) := fun P => by
    rw [one_smul, one_smul]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (by rw [dist_self, zero_add])
  have h2 := lower_profile_dist_le_sqrt_card hNTenLeQ hLogQBound4 J ζ hNondegBW
  refine (dist_triangle _ (StructuralData.lowerProfile (fun α => (J α).toRationalApproximantFamily.toStructuralData) (fun o => liftAdd (B o) (e.shearMatrix u (Z o))) ⊞₂
    (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B) _).trans ?_
  refine (add_le_add (h1 _) h2).trans ?_
  have hM := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hϖ := Real.sqrt_nonneg (10 * Real.log denominator3 / denominator3)
  have h5 : 5 / sc.T ≤ 10 / sc.T := div_le_div_of_nonneg_right (by norm_num) hTPos4.le
  calc dist (partitionValue w.A.toEquivariantModel B') (partitionValue w.A.toEquivariantModel B) + 1 / sc.T * √(Fintype.card σ)
      ≤ √(Fintype.card σ) * (4 * √(10 * Real.log denominator3 / denominator3) + 4 / sc.T) + 1 / sc.T * √(Fintype.card σ) := by
        linarith
    _ = √(Fintype.card σ) * (4 * √(10 * Real.log denominator3 / denominator3) + 5 / sc.T) := by ring
    _ ≤ √(Fintype.card σ) * (5 * √(10 * Real.log denominator3 / denominator3) + 10 / sc.T) :=
        mul_le_mul_of_nonneg_left (by linarith) hM

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox
