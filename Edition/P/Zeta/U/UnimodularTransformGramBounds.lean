/- Reading edition
Shows integer matrices invertible modulo p preserve nondegeneracy and that Gram pairings
of cones and combined approximants are controlled after such transforms, up to a
1000eT·card error.
-/

module

public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.Zeta.B.BlockLinearActionOnCones
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.I.IndexedPartitionElementLocality
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.Zeta.P.PartitionGramTransferFromPrimes
public import P.Zeta.C.CombinedApproximantConeReduction
public import P.Zeta.P.PrimePowerMatrixReduction

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

section CharP

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem nondegenerate_coord10 {F : SampleDomain → σ → ZMod (p ^ n)} (hF : Uniform2 F) (α : σ) : Uniform2 fun ω => F ω α :=
  ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α

private theorem gram_cone_partition_mono2 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α))
    (hB : ∀ α, IsDecreasingProfile n (B α)) (hle : ∀ α m μ, A α m μ ≤ B α m μ) {F : SampleDomain → σ → ZMod (p ^ n)}
    (hF : Uniform2 F) {Γ : Type} {V : SampleDomain → Γ} (hV : Loc V) :
    pairing2 (coneSum2 S n A F) (partitionValue W V) ≤ pairing2 (coneSum2 S n B F) (partitionValue W V) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ α m μ, B α m μ ≤ ρ := by
    choose b hb using fun α => (hB α).2.1
    exact ⟨∑ α, b α, fun α m μ =>
      (hb α m μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  obtain ⟨I₁, hI₁⟩ := hF.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hPairDependsOnUnion : DependsOn (pair2 F V) ((I₁ ∪ I₂ : Finset CoordSlot) : Set CoordSlot) :=
    Locality.pair_dependsOn_support hI₁ hI₂
  obtain ⟨C, J, hDisjoint, hC, hJSpec⟩ := exists_disjoint_uniform_copy (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have hCDependsOn : DependsOn C (J : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hJSpec
  have hCFVIndep : Indep C (pair2 F V) := indep_of_disjoint_supports hCDependsOn hPairDependsOnUnion hDisjoint.symm
  have hCF : Indep C F :=
    hCFVIndep.mono (Locality.factors_through_self C) (Locality.fst_factors_through_pair F V)
  have hCVIndep : Indep C V :=
    hCFVIndep.mono (Locality.factors_through_self C) (Locality.snd_factors_through_pair F V)
  have hCFNondeg : Uniform2 (pair2 C F) := nondegenerate_pair_iff.2 ⟨hC, hF, hCF⟩
  obtain ⟨G, hGEqSub⟩ : ∃ G : SampleDomain → σ → ZMod (p ^ n), G = fun ω => F ω - C ω := ⟨_, rfl⟩
  have hGCNondeg : Uniform2 (pair2 G C) := by
    have h := Uniform2.pair_add_function_of_snd hCFNondeg.swap (fun c => -c)
    rw [hGEqSub]
    simpa only [sub_eq_add_neg] using h
  have hCGNondeg : Uniform2 (pair2 C G) := hGCNondeg.swap
  have hG : Uniform2 G := hGCNondeg.toPaired
  have hGCIndep : Indep G C := hGCNondeg.linear_independent_of_cover
  have hFCIndep : Indep F C := hCF.symm
  have hAddGC : (fun ω => G ω + C ω) = F := by
    funext ω
    rw [hGEqSub]
    exact sub_add_cancel (F ω) (C ω)
  have hAddCG : (fun ω => C ω + G ω) = F := by
    funext ω
    rw [hGEqSub]
    exact add_sub_cancel (C ω) (F ω)
  have hNA := cone_sum_equivariant_polar S hA
  have hNB := cone_sum_equivariant_polar S hB
  have hGInPolar : InFixedPolar (coneSum2 S n B G) := hNB.outputNode G hG
  have hGFixed : Invariant2 G (coneSum2 S n B G) := cone_sum_fixed_by_stabilizer S hB hG
  have hFInPolar : InFixedPolar (coneSum2 S n B F) := hNB.outputNode F hF
  have hFFixed : Invariant2 F (coneSum2 S n B F) := cone_sum_fixed_by_stabilizer S hB hF
  have hVFixed : Invariant2 V (partitionValue W V) := partitionElement_fixedByStabilizer ⟨I₂, hI₂⟩
  have hACProperty : InFixedPolar (coneSum2 S n A C) := hNA.outputNode C hC
  have hfC : Invariant2 C (coneSum2 S n A C) := cone_sum_fixed_by_stabilizer S hA hC
  have hSmulPartFixed : Invariant2 C (ρ • partitionValue W C) := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hC.1) ρ
  have hpos : 0 ≤ pairing2 (coneSum2 S n B G) (partitionValue W V) := by
    rw [MetricCone.inner_comm]
    show 0 ≤ pairing2 (partitionValue W V) (coneSum Finset.univ fun α => layeredDigitSum S n (B α) fun ω => G ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_inner_le_inner_finset_box_sum (partitionValue W V) Finset.univ _)
    rw [MetricCone.inner_comm]
    exact gram_layered_digit_sum_nonneg S (hB α) (nondegenerate_coord10 hG α) (hVFixed.fixed_by_finite_coord_stabilizer ⟨I₂, hI₂⟩)
  have h1 : pairing2 (coneSum2 S n A F) (partitionValue W V) ≤ pairing2 (coneSum2 S n A F ⊞₂ coneSum2 S n B G) (partitionValue W V) := by
    have hb := MetricCone.inner_box_left_of_compatible (partitionValue W V) (coneSum2 S n A F) (coneSum2 S n B G)
    rw [MetricCone.inner_comm (partitionValue W V) (coneSum2 S n A F), MetricCone.inner_comm (partitionValue W V) (coneSum2 S n B G),
      MetricCone.inner_comm (partitionValue W V)] at hb
    linarith
  have h2 : coneSum2 S n A F ⊞₂ coneSum2 S n B G = coneSum2 S n A C ⊞₂ coneSum2 S n B G := by
    have h := weighted_family_mono S hA hB (fun α i μ _ => hle α i μ) C G hCGNondeg
    rw [hAddCG] at h
    exact h
  have h0 : pairing2 (ρ • partitionValue W C) (partitionValue W V) = 0 :=
    gram_eq_zero_of_indep hCVIndep (InFixedPolar.smul (polar_partitionElement hC.1) ρ) hSmulPartFixed hVFixed
  have h3 : pairing2 (coneSum2 S n A C ⊞₂ coneSum2 S n B G) (partitionValue W V) ≤
      pairing2 ((coneSum2 S n A C ⊞₂ coneSum2 S n B G) ⊞₂ ρ • partitionValue W C) (partitionValue W V) := by
    have hb := MetricCone.inner_box_left_of_compatible (partitionValue W V) (coneSum2 S n A C ⊞₂ coneSum2 S n B G) (ρ • partitionValue W C)
    rw [MetricCone.inner_comm (partitionValue W V) (coneSum2 S n A C ⊞₂ coneSum2 S n B G), MetricCone.inner_comm (partitionValue W V) (ρ • partitionValue W C),
      MetricCone.inner_comm (partitionValue W V)] at hb
    linarith
  have e1 : (coneSum2 S n A C ⊞₂ coneSum2 S n B G) ⊞₂ ρ • partitionValue W C =
      coneSum2 S n A C ⊞₂ (coneSum2 S n B G ⊞₂ ρ • partitionValue W C) := by
    rw [MetricCone.box_comm (coneSum2 S n A C) (coneSum2 S n B G), ← (dist_box_and_assoc_of_indep hGCIndep hGInPolar hGFixed hfC hSmulPartFixed).2]
    exact TowerApproximation.box_interchange_of_indep hGCIndep hGInPolar hGFixed hfC hSmulPartFixed
  have e2 : coneSum2 S n B G ⊞₂ ρ • partitionValue W C = coneSum2 S n B F ⊞₂ ρ • partitionValue W C := by
    have h := cone_sum_le_scaled_partition S hB (fun α μ _ => hρ α 0 μ) G C hGCNondeg
    rw [hAddGC] at h
    exact h.symm
  have hNestedSumEq : coneSum2 S n A C ⊞₂ (coneSum2 S n B F ⊞₂ ρ • partitionValue W C) =
      coneSum2 S n B F ⊞₂ (coneSum2 S n A C ⊞₂ ρ • partitionValue W C) :=
    (TowerApproximation.box_interchange_of_indep hFCIndep hFInPolar hFFixed hfC hSmulPartFixed).symm
  have hPartCEq : partitionValue W C = partitionValue W (restrictTo J) :=
    (SignedDigitExpansion.Is.top hJSpec).symm.trans
      (SignedDigitExpansion.Is.top ((Locality.copySupport_is_iff_ker_eq_agreeOn).2 (ker_restrict J)))
  have hX : InFixedPolar (coneSum2 S n A C ⊞₂ ρ • partitionValue W C) := by
    have hk := SupportedOn.eval_pairing_cancels (W := W) (hfC.supported_on_of_depends_on hCDependsOn)
    have hPartJProp : FinitelySupported (partitionValue W (restrictTo J)) :=
      ⟨J, (partitionElement_fixedByStabilizer (Locality.loc_restrict J)).supported_on_of_depends_on (Locality.restrict_dependsOn J)⟩
    have h := (polar_box_smul_opposites (partition_index_opposite J) ⟨polar_partitionElement (Locality.loc_restrict J), hPartJProp⟩
      ⟨SupportedStabilizerProjections.index_element_in_fixed_polar J, ⟨J, SupportedStabilizerProjections.supported_index_element J⟩⟩ hACProperty hk ρ).1
    rw [hPartCEq]
    exact h
  have hSumFixedByC : Invariant2 C (coneSum2 S n A C ⊞₂ ρ • partitionValue W C) := TowerApproximation.fixed_box hfC hSmulPartFixed
  have h5 : pairing2 (coneSum2 S n B F ⊞₂ (coneSum2 S n A C ⊞₂ ρ • partitionValue W C)) (partitionValue W V) = pairing2 (coneSum2 S n B F) (partitionValue W V) := by
    rw [MetricCone.box_comm]
    exact DigitPartitions.gram_box_indep hCFVIndep hX hSumFixedByC (hFFixed.mono (Locality.fst_factors_through_pair F V))
      (hVFixed.mono (Locality.snd_factors_through_pair F V))
  rw [e1, e2, hNestedSumEq, h5] at h3
  rw [h2] at h1
  linarith

theorem gram_cone_unimodular_le {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α))
    (hs : IsDecreasingProfile n s) (hle : ∀ α m μ, a α m μ ≤ s m μ) (g : Matrix σ σ ℤ)
    (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) {Γ : Type}
    {V : SampleDomain → Γ} (hV : Loc V) :
    pairing2 (coneSum2 S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (partitionValue W V) ≤
      pairing2 (coneSum2 S n (fun _ => s) E) (partitionValue W V) := by
  have hDetOne5 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have hDetAlg : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [hDetOne5, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  have hMappedMatrixUnit : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))) := (Matrix.isUnit_iff_isUnit_det _).2 hDetAlg
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDetAlg]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDetAlg] }
  have hCompENondeg : Uniform2 fun ω => e (E ω) := hE.comp (uniform_fibers_equiv e)
  have hUnitMatrixEval : ∀ v : σ → ZMod (p ^ n),
      ZetaTheory.GridApproximation.blockMatrixAct (fun x : Unit × σ => x.2) (hMappedMatrixUnit.unit : Matrix σ σ (ZMod (p ^ n))) v =
        g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v := by
    intro v
    funext t
    simp only [ZetaTheory.GridApproximation.blockMatrixAct]
    split_ifs with h
    · have hc : h.choose.2 = t := h.choose_spec
      simp only [hc, IsUnit.unit_spec, Matrix.mulVec, dotProduct]
    · exact absurd ⟨((), t), rfl⟩ h
  have hgl := ZetaTheory.GridApproximation.cone_blockAct_unit S (κ := Unit) (e := fun x : Unit × σ => x.2)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h) (A := fun _ => s) (fun _ => hs)
    (fun _ _ _ => rfl) hMappedMatrixUnit.unit hE
  simp only [hUnitMatrixEval] at hgl
  calc pairing2 (coneSum2 S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (partitionValue W V)
      ≤ pairing2 (coneSum2 S n (fun _ => s) fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (partitionValue W V) :=
        gram_cone_partition_mono2 S ha (fun _ => hs) hle hCompENondeg hV
    _ = pairing2 (coneSum2 S n (fun _ => s) E) (partitionValue W V) := by rw [hgl]

end CharP

section Frame

private theorem nondegenerate_int_matrix_mulVec {p : ℕ} [Fact p.Prime] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (g : Matrix σ σ ℤ) (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) :
    Uniform2 fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω := by
  have hDetOne5 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have hDetAlg : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [hDetOne5, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDetAlg]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDetAlg] }
  exact hE.comp (uniform_fibers_equiv e)

end Frame

section Rat

variable (w : ZeroEstimates.Setup2) {σ : Type} [Fintype σ] [DecidableEq σ]

theorem gram_combined_approximant_le {sc : InfiniteDepthScaling} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (hle : ∀ α m μ, a α m μ ≤ s m μ)
    (J : ∀ α, w.VanishingWeights sc (q' α) (a α)) (J' : ∀ α, w.VanishingWeights sc (q α) s) (g : Matrix σ σ ℤ)
    (hDetUnit9 : ∀ P ∈ sc.ω.S, IsUnit ((g.det : ℤ) : ZMod (P : ℕ))) {X : ∀ α, SampleDomain → ZMod (q α)}
    {X' : ∀ α, SampleDomain → ZMod (q' α)} (hX : Uniform2 fun ω α => X α ω) (hX' : Uniform2 fun ω α => X' α ω)
    (hXBound9 : ∀ α, prob (fun ω => lift2 (X' α) ω ≠ ∑ β, g α β * lift2 (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : SampleDomain → Γ}
    (hV : Loc V) (hHeightLe36 : H V ≤ sc.T) :
    pairing2 (w.combinedApproximant J X') (partitionValue w.A.toEquivariantModel V) ≤
      pairing2 (w.combinedApproximant J' X) (partitionValue w.A.toEquivariantModel V) + 1000 * sc.e * sc.T * Fintype.card σ := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h1 : w.combinedApproximant J X' = 0 := by
      unfold Setup2.combinedApproximant coneSum
      simp [Finset.univ_eq_empty]
    have h2 : w.combinedApproximant J' X = 0 := by
      unfold Setup2.combinedApproximant coneSum
      simp [Finset.univ_eq_empty]
    rw [h1, h2]
    simp
  obtain ⟨α₀⟩ := hσ
  have hs : IsDecreasingProfile sc.n s := (J' α₀).toBoundedStep
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have he : 0 < sc.e := sc.tPowInvPos
  have hτ : 0 < sc.τ := sc.tauPos
  have hSqrtTSq : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hSqrtTNonneg : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hOneLeSqrtT : 1 ≤ √sc.T := by nlinarith only [hSqrtTSq, hSqrtTNonneg, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [hOneLeSqrtT, hSqrtTNonneg, hSqrtTSq]
  have hNormSqEqHV : norm2 (partitionValue w.A.toEquivariantModel V) ^ 2 = H V := normFromZero_partitionElement_sq hV
  have hNormNonneg : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel V) := normOf_nonneg _
  have hNormLeSqrtT : norm2 (partitionValue w.A.toEquivariantModel V) ≤ √sc.T := by nlinarith only [hNormSqEqHV, hHeightLe36, hSqrtTSq, hNormNonneg, hSqrtTNonneg]
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨δ, hDeltaEq⟩ : ∃ d : ℝ, d = 66 * (Fintype.card σ : ℝ) * sc.e * norm2 (partitionValue w.A.toEquivariantModel V) :=
    ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [hDeltaEq]; positivity
  have hA := ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer.dist_reduced_combined_cones_le w J hX' hN
  have hB := ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer.dist_reduced_combined_cones_le w J' hX hN
  have hP : sc.ω.ForMostGoodPrimes (1 / 4) fun P =>
      ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) →
        (∀ α, prob (fun ω => E α ω ≠ project2 _ (lift2 (X α)) ω) ≤ sc.τ) →
        pairing2 (w.A.restrictValue P (w.combinedApproximant J X')) (partitionValue (w.A.res P) V) ≤
          1 * pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n s (E α)) (partitionValue (w.A.res P) V) + δ := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hA hB) (by norm_num) ?_
    rintro P hPMem ⟨hA2, hBControl⟩ E hENondeg hEEstimate
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPMem
    obtain ⟨Ê, hLiftedE, hApproxData, hApproxBound6⟩ := ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer.exists_matrix_compatible_residues g hPMem hX hXBound9 hq
    obtain ⟨G, hG⟩ : ∃ G : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        G = fun α ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) α := ⟨_, rfl⟩
    have hGNondeg : Uniform2 fun ω α => G α ω := by
      rw [hG]
      exact nondegenerate_int_matrix_mulVec g (hDetUnit9 P hPMem) hLiftedE
    have hDisagreementLeTau : ∀ α, prob (fun ω => G α ω ≠ project2 _ (lift2 (X' α)) ω) ≤ sc.τ := by
      rw [hG]
      exact hApproxBound6
    have hLiftError : ∀ α, prob (fun ω => Ê α ω ≠ project2 _ (lift2 (X α)) ω) ≤ sc.τ := fun α =>
      (hApproxData α).trans (by linarith)
    have d1 := hA2 G hGNondeg hDisagreementLeTau
    have d2 := hBControl Ê hLiftedE hLiftError
    have d3 := hBControl E hENondeg hEEstimate
    have hrf : w.A.restrictValue P (partitionValue w.A.toEquivariantModel V) = partitionValue (w.A.res P) V := reduce_partitionElement P hV
    have hRestrictedNormEq : norm2 (partitionValue (w.A.res P) V) = norm2 (partitionValue w.A.toEquivariantModel V) := by
      rw [← hrf, ArithmeticModel.norm_reduce]
    have hConeSumGEq : (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (G α)) =
        (w.core P).shiftIncrement (coneSum2 (w.sys P h7) sc.n a fun ω =>
          g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) := by
      rw [hG]
      simp only [Setup2.cone2, dif_pos h7, coneSum2, ZeroEstimates.shift_finsetBoxSum]
    have hLiftedConeSumEq : (coneSum Finset.univ fun α => w.cone2 P sc.n s (Ê α)) =
        (w.core P).shiftIncrement (coneSum2 (w.sys P h7) sc.n (fun _ => s) fun ω β => Ê β ω) := by
      simp only [Setup2.cone2, dif_pos h7, coneSum2, ZeroEstimates.shift_finsetBoxSum]
    have hmono := gram_cone_unimodular_le (w.sys P h7) (fun α => (J α).toBoundedStep) hs hle g (hDetUnit9 P hPMem) hLiftedE hV
    have hConeGramLe : pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (G α)) (partitionValue (w.A.res P) V) ≤
        pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n s (Ê α)) (partitionValue (w.A.res P) V) := by
      rw [hConeSumGEq, hLiftedConeSumEq, ← (w.core P).pushforward_partitionElement hV, ((w.core P).gram_norm_pushforward _ _).1, ((w.core P).gram_norm_pushforward _ _).1]
      exact hmono
    have L : ∀ x y : (w.A.res P).M.F, pairing2 x (partitionValue (w.A.res P) V) ≤
        pairing2 y (partitionValue (w.A.res P) V) + norm2 (partitionValue (w.A.res P) V) * dist x y := fun x y => by
      have h1 := inner_sub_le_norm_mul_dist (partitionValue (w.A.res P) V) x y
      rw [MetricCone.inner_comm (partitionValue (w.A.res P) V), MetricCone.inner_comm (partitionValue (w.A.res P) V)] at h1
      exact sub_le_iff_le_add'.mp h1
    have l1 := L (w.A.restrictValue P (w.combinedApproximant J X')) (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (G α))
    have hLiftedSumComparison := L (coneSum Finset.univ fun α => w.cone2 P sc.n s (Ê α)) (w.A.restrictValue P (w.combinedApproximant J' X))
    have hESumComparison := L (w.A.restrictValue P (w.combinedApproximant J' X)) (coneSum Finset.univ fun α => w.cone2 P sc.n s (E α))
    rw [hRestrictedNormEq] at l1 hLiftedSumComparison hESumComparison
    rw [dist_comm] at hLiftedSumComparison
    have m1 := mul_le_mul_of_nonneg_left d1 hNormNonneg
    have hScaledLeftEstimate := mul_le_mul_of_nonneg_left d2 hNormNonneg
    have hScaledRightEstimate := mul_le_mul_of_nonneg_left d3 hNormNonneg
    rw [hDeltaEq]
    nlinarith only [l1, hLiftedSumComparison, hESumComparison, m1, hScaledLeftEstimate, hScaledRightEstimate, hConeGramLe]
  have key := ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer.gram_partition_le_of_prime_bounds w J' hX hq hN hV hHeightLe36 (w.combinedApproximant J X') zero_le_one hδ hP
  have hb : (Fintype.card σ : ℝ) * sc.e * norm2 (partitionValue w.A.toEquivariantModel V) ≤ (Fintype.card σ : ℝ) * sc.e * sc.T :=
    mul_le_mul_of_nonneg_left (hNormLeSqrtT.trans hsq) (by positivity)
  have hp : 0 ≤ sc.e * sc.T * (Fintype.card σ : ℝ) := by positivity
  rw [hDeltaEq] at key
  nlinarith only [key, hb, hp]

end Rat

end ZetaTheory.SelectedCoordinatePairs
