/- Reading edition
Evaluates the projective embedding and the paired cone at zero. Bounds norms and Gram
quantities of threshold profiles by multiples of M. Approximates orbit field elements
within tη by explicit digit sums plus fixed vectors.
-/

module
public import P.AuxiliaryBounds.C.ChebyshevGeneralPositionSetup
public import P.AuxiliaryBounds.L.LayeredDigitSumNormBounds
public import P.AuxiliaryBounds.D.DigitSumTermModelIdentities
public import P.AuxiliaryBounds.S.ShearPairShiftedSteps
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities
public import P.AuxiliaryBounds.D.DigitSumMidpointDistances

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} {system : Scheme2 D} {n : ℕ}
  {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CoordSlot}
  {G : Subgroup RenamingGroup} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η errorTerm9 ζ : ℝ}

theorem projEmbedding_zero :
    embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  show OnePoint.map (algebraMap (ZMod p) (PrimeFieldClosure p)) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp only [OnePoint.map]
  exact congrArg Option.some (map_zero _)

omit [W.IsDense] in
theorem pairedCone_at_zero (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) :
    pairedCone system n a c E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = layeredDigitSum system n a E₁ ⊞₂ layeredDigitSum system n c E₂ := by
  have h : projectiveForm (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω
    show E₁ ω + (((0 : ZMod p).val : ℕ) : ZMod (p ^ n)) * E₂ ω = E₁ ω
    simp
  show layeredDigitSum system n a (projectiveForm E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) ⊞₂
    layeredDigitSum system n c (projectiveCompanion E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) = _
  rw [h]
  rfl

theorem norm_profile_digit_sum_le (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ) :
    norm2 (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord) ≤ 6 * M ^ 2 := by
  have hb := aux_profiles_decreasing F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine norm_layeredSum_pair_le system F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.exists_uniform_multiplier_of_lifts
  · have := (profiles_le_add F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (ZeroEstimates.upperThreshold2 (signedRampDifference t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (profiles_le_add F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (ZeroEstimates.lowerThreshold2 e om i μ : ℝ) ≤ 4 * M
    linarith

theorem blockMinGram_profiles_le (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ) :
    blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om) ≤ 36 * M ^ 4 := by
  have hb := aux_profiles_decreasing F.hyps
  have h := Cone.SaturatedFiltration.normSq_shiftedStep_eq system (a := boundedXProfile t lam e om) (c := sideLengthProfile e om) hb.1 hb.2 F.exists_uniform_multiplier_of_lifts
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [pairedCone_at_zero] at h
  have hFSpec := norm_profile_digit_sum_le F
  have h0 := normOf_nonneg (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord)
  rw [← h]
  calc norm2 (layeredDigitSum system n (boundedXProfile t lam e om) firstCoord ⊞₂ layeredDigitSum system n (sideLengthProfile e om) secondCoord) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem neg_eq_smul_index_element (g : RenamingGroup) : (⟨g, I₀⟩ : SignedDigitExpansion).neg2 W = g • indexElement W I₀ := rfl

theorem exceptionRate_toNNReal_eq (he : 0 ≤ e) : (ExceptionRate.exceptionRateNNReal e).toNNReal = 1 / 2 + e.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by unfold ExceptionRate.exceptionRateNNReal; positivity)]
  simp [ExceptionRate.exceptionRateNNReal, Real.coe_toNNReal _ he]

theorem dist_orbitFieldElement_le (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ)
    (θ : (Bool × Fin H') × G) (Z : W.M.F) (hDataZ : dist (partitionValue W (shiftedDigitCombination Y N' (Branching.branchSpace Y H' θ.1))) Z ≤ η) :
    dist (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G θ)
      (t.toNNReal • ((digitPairSum system n om firstCoord secondCoord ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : RenamingGroup) • indexElement W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold orbitFieldElement
  rw [MetricCone.dist_smul_smul, Real.coe_toNNReal _ (by linarith)]
  have h1 := dist_box_eq_of_compatible (digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W (shiftedDigitCombination Y N' (Branching.branchSpace Y H' θ.1)))
    ((1 / 2 + e.toNNReal) • ((θ.2 : RenamingGroup) • indexElement W I₀)) (digitPairSum system n om firstCoord secondCoord ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : RenamingGroup) • indexElement W I₀))
  have h2 := dist_box_eq_of_compatible (digitPairSum system n om firstCoord secondCoord) (partitionValue W (shiftedDigitCombination Y N' (Branching.branchSpace Y H' θ.1))) (digitPairSum system n om firstCoord secondCoord) Z
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem exists_fixed_orbit_approx (F : ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η errorTerm9 ζ)
    (θ : (Bool × Fin H') × G) :
    ∃ y : W.M.F, FixedByFiniteCoordStabilizer y ∧ dist (orbitFieldElement system n om firstCoord secondCoord t e Y N' H' I₀ G θ)
      (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n)
          (fun o => firstCoord o + ((Branching.branchSpace Y H' θ.1 : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord) ⊞₂ y) ⊞₂
        (ExceptionRate.exceptionRateNNReal e).toNNReal • (⟨(θ.2 : RenamingGroup), I₀⟩ : SignedDigitExpansion).neg2 W)) ≤ t * η := by
  have hom : IsDecreasingProfile n om := by
    refine Cone.MidpointGeometry.isDecreasingProfile_mono2 F.hyps.toBoundedStep ?_
    have h1 := F.hyps.hNBound5
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.tPowInvPos; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [neg_eq_smul_index_element, exceptionRate_toNNReal_eq F.hyps.tPowInvPos.le]
  have hPSubYLe : (p : ℤ) - Y ≤ H' := by
    have h1 : (p : ℝ) - Y ≤ H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.hPrimeGapLe]
    exact_mod_cast h1
  have hYLeP : (Y : ℤ) ≤ p := by exact_mod_cast F.hYLeP
  have hj := θ.1.2.isLt
  rcases hb : θ.1.1 with _ | _
  · have hWitness : Branching.branchSpace Y H' θ.1 = (θ.1.2 : ℤ) + 1 := by simp [Branching.branchSpace, hb]
    obtain ⟨approxData3⟩ := F.edges ((θ.1.2 : ℤ) + 1) (abs_le.mpr ⟨by    omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc approxData3.residueWithLabel := approxData3.nondegenerate_top_digit_pairs.1.1.comp Prod.snd
    refine ⟨partitionValue W approxData3.residueWithLabel, (partitionElement_fixedByStabilizer hl).fixed_by_finite_coord_stabilizer hl, ?_⟩
    rw [hWitness, ← (approxData3.split_top_digit_partition_terms system F.hw hom F.exists_uniform_multiplier_of_lifts).1, digitSum_shift_boxAdd_eq system F.exists_uniform_multiplier_of_lifts hom]
    exact dist_orbitFieldElement_le F θ _ (by rw [hWitness]; exact approxData3.controlled_approx_of_same_point)
  · have hWitness : Branching.branchSpace Y H' θ.1 = (Y : ℤ) + θ.1.2 + 1 - p + p := by simp [Branching.branchSpace, hb]
    obtain ⟨approxData3⟩ := F.edges ((Y : ℤ) + θ.1.2 + 1 - p) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc approxData3.rightTopDigitPair := approxData3.nondegenerate_top_digit_pairs.2.1.comp Prod.snd
    have hTermModel := (approxData3.split_top_digit_partition_terms system F.hw hom F.exists_uniform_multiplier_of_lifts).2
    have hTermBase := approxData3.hApproxBound2
    refine ⟨partitionValue W approxData3.rightTopDigitPair, (partitionElement_fixedByStabilizer hl).fixed_by_finite_coord_stabilizer hl, ?_⟩
    rw [hWitness, ← hTermModel, digitSum_shift_boxAdd_eq system F.exists_uniform_multiplier_of_lifts hom]
    exact dist_orbitFieldElement_le F θ _ (by rw [hWitness]; exact hTermBase)

end ZeroEstimates
