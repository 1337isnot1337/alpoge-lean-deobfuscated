/- Reading edition
Under general-position data, bounds the norms and Gram quantities of threshold profiles by
multiples of M. Approximates orbit field elements within tη by explicit digit sums plus
stabilizer-fixed vectors.
-/

module
public import P.AuxiliaryBounds.G.GeneralPositionOrbitData
public import P.AuxiliaryBounds.O.OrbitFieldElementApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} {system : Scheme2 D} {n : ℕ}
  {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CoordSlot}
  {G : Subgroup RenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → SampleDomain → ℤ} {ε₁ δ' δ M η errorTerm9 ζ ρ : ℝ}

theorem norm_profile_digit_sum_le (F : GeneralPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η errorTerm9 ζ ρ) :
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

theorem blockMinGram_profiles_le (F : GeneralPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η errorTerm9 ζ ρ) :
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

theorem dist_orbitFieldElement_le (F : GeneralPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η errorTerm9 ζ ρ) (θ : Θ × G) (Z : W.M.F) (hDataZ : dist (partitionValue W (Lv (ν θ.1))) Z ≤ η) :
    dist (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • ((digitPairSum system n om firstCoord secondCoord ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : RenamingGroup) • indexElement W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold orbitFieldElement
  rw [MetricCone.dist_smul_smul, Real.coe_toNNReal _ (by linarith)]
  have h1 := dist_box_eq_of_compatible (digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W ((Lv ∘ ν) θ.1))
    ((1 / 2 + e.toNNReal) • ((θ.2 : RenamingGroup) • indexElement W I₀)) (digitPairSum system n om firstCoord secondCoord ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : RenamingGroup) • indexElement W I₀))
  have h2 := dist_box_eq_of_compatible (digitPairSum system n om firstCoord secondCoord) (partitionValue W ((Lv ∘ ν) θ.1)) (digitPairSum system n om firstCoord secondCoord) Z
  have hZ' : dist (partitionValue W ((Lv ∘ ν) θ.1)) Z ≤ η := hDataZ
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem exists_fixed_orbit_approx (F : GeneralPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η errorTerm9 ζ ρ) (θ : Θ × G) :
    ∃ y : W.M.F, FixedByFiniteCoordStabilizer y ∧ dist (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n)
          (fun o => firstCoord o + ((sl (ν θ.1) : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord) ⊞₂ y) ⊞₂
        (ExceptionRate.exceptionRateNNReal e).toNNReal • (⟨(θ.2 : RenamingGroup), I₀⟩ : SignedDigitExpansion).neg2 W)) ≤ t * η := by
  have hom : IsDecreasingProfile n om := by
    refine Cone.MidpointGeometry.isDecreasingProfile_mono2 F.hyps.toBoundedStep ?_
    have h1 := F.hyps.hNBound5
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.tPowInvPos; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [neg_eq_smul_index_element, exceptionRate_toNNReal_eq F.hyps.tPowInvPos.le]
  obtain ⟨v, L', h⟩ := F.lifts.liftWitness2 θ.1
  rcases h with ⟨hv, ⟨witness⟩⟩ | ⟨hv, ⟨witness⟩⟩
  · have hl : Loc witness.residueWithLabel := witness.nondegenerate_top_digit_pairs.1.1.comp Prod.snd
    refine ⟨partitionValue W witness.residueWithLabel, (partitionElement_fixedByStabilizer hl).fixed_by_finite_coord_stabilizer hl, ?_⟩
    rw [← hv, ← (witness.split_top_digit_partition_terms system F.hw hom F.exists_uniform_multiplier_of_lifts).1, digitSum_shift_boxAdd_eq system F.exists_uniform_multiplier_of_lifts hom]
    exact dist_orbitFieldElement_le F θ _ witness.controlled_approx_of_same_point
  · have hl : Loc witness.rightTopDigitPair := witness.nondegenerate_top_digit_pairs.2.1.comp Prod.snd
    refine ⟨partitionValue W witness.rightTopDigitPair, (partitionElement_fixedByStabilizer hl).fixed_by_finite_coord_stabilizer hl, ?_⟩
    rw [← hv, ← (witness.split_top_digit_partition_terms system F.hw hom F.exists_uniform_multiplier_of_lifts).2, digitSum_shift_boxAdd_eq system F.exists_uniform_multiplier_of_lifts hom]
    exact dist_orbitFieldElement_le F θ _ witness.hApproxBound2

end ZeroEstimates.Field.Quantitative2.GeneralPosition2
