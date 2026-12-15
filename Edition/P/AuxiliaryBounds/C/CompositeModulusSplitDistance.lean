/- Reading edition
Bounds the distance between a composite modulus realization and a split combination of
coarse and fine parts by ρ times the square root of the index count.
-/

module
public import P.AuxiliaryBounds.G.GoodCombinedPointAssemblyPart2
public import P.AuxiliaryBounds.I.IndependentBoxSumIsometry
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.P.PolarFixedTangentSets

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem Setup2.dist_composite_split_le_sqrt_card (sc sc₁ : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Lp : ℕ} (hConstants2 : κ → TowerConstants2 g Lp) (iA tA : κ → ℕ) {m0 v₁ q : ℕ} {M v' targetModulus : κ → ℕ} [NeZero m0]
    [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (targetModulus k)] [NeZero q]
    (hA : ∀ k, targetModulus k = m0 * M k * v₁) (hq : ∀ k, q = targetModulus k * v' k)
    (weightsA : ∀ k, w.VanishingWeights sc₁ 1 (targetModulus k) (g.bandIndicatorProfile (iA k) (tA k))) (JB : ∀ k, w.VanishingWeights sc σ q ((hConstants2 k).truncatedDifferenceProfile (iA k)))
    (J : ∀ k, w.VanishingWeightsFamily sc (M k) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA k) (tA k)) ((hConstants2 k).towerRect (iA k)) τ').toBoundedStep))
    {ρ : ℝ}
    (hDistBound20 : ∀ k (Y : SampleDomain → ResidueVector w.D q), Uniform2 Y →
      dist (((weightsA k).Y (fun o => reduceCoords (targetModulus k) (Y o)) ⊞₂ ((JB k).Y Y ⊞₂ partitionValue w.W (fun o => highResidues (targetModulus k) (v' k) (Y o)))) ⊞₂
          partitionValue w.W (fun o => lowOuterResidues m0 (M k) v₁ (targetModulus k) (Y o)))
        (w.sumVanishingWeights (J k) (fun o => midResidues m0 (M k) (Y o)) ⊞₂ partitionValue w.W (fun o => outerResidues m0 (M k) (v₁ * v' k) (Y o))) ≤ ρ)
    (X : κ → SampleDomain → ResidueVector w.D q) (hX : Uniform2 fun o k => X k o) :
    dist ((w.combinedApproximant weightsA (fun k o => reduceCoords (targetModulus k) (X k o)) ⊞₂
          (w.combinedApproximant JB X ⊞₂ partitionValue w.W (fun o k => highResidues (targetModulus k) (v' k) (X k o)))) ⊞₂
        partitionValue w.W (fun o k => lowOuterResidues m0 (M k) v₁ (targetModulus k) (X k o)))
      (w.combinedConjugateBoxSum J (fun k o => midResidues m0 (M k) (X k o)) ⊞₂ partitionValue w.W (fun o k => outerResidues m0 (M k) (v₁ * v' k) (X k o))) ≤
      ρ * Real.sqrt (Fintype.card κ) := by
  classical
  obtain ⟨hNondegEach, hNondegAux⟩ := nondegenerate_family_iff.1 hX
  have hcone : ∀ k, IsBoxCone (stabilizerSlice2 w.toLocalExpansionData (X k)) := fun k => tangent_realization_stabilizer_slice2 w.toLocalExpansionData (X k)
  have hLowNondeg : ∀ k, Uniform2 (fun o => reduceCoords (targetModulus k) (X k o)) := fun k =>
    Locality.nondegenerate_fst_of_pair (nondegenerate_low_high_pair (hA k) (hq k) (hNondegEach k))
  have hmid : ∀ k, Uniform2 (fun o => midResidues m0 (M k) (X k o)) := fun k =>
    Locality.nondegenerate_fst_of_pair (nondegenerate_mid_outer_pair (hA k) (hq k) (hNondegEach k))
  have hLowMem : ∀ k, (weightsA k).Y (fun o => reduceCoords (targetModulus k) (X k o)) ∈ stabilizerSlice2 w.toLocalExpansionData (X k) := fun k =>
    ⟨((weightsA k).fix _ (hLowNondeg k)).mono (fun o o' h => congrArg (reduceCoords (targetModulus k)) h), (weightsA k).outputNode _ (hLowNondeg k)⟩
  have hfb : ∀ k, (JB k).Y (X k) ∈ stabilizerSlice2 w.toLocalExpansionData (X k) := fun k =>
    ⟨(JB k).fix _ (hNondegEach k), (JB k).outputNode _ (hNondegEach k)⟩
  have hBoxMem : ∀ k {Δ : Type} (f : ResidueVector w.D q → Δ), partitionValue w.W (fun o => f (X k o)) ∈ stabilizerSlice2 w.toLocalExpansionData (X k) :=
    fun k Δ f => ⟨(partitionElement_fixedByStabilizer (W := w.W) ((hNondegAux.1 k).comp f)).mono (fun o o' h => congrArg f h),
      polar_partitionElement (W := w.W) ((hNondegAux.1 k).comp f)⟩
  have hfm : ∀ k, w.sumVanishingWeights (J k) (fun o => midResidues m0 (M k) (X k o)) ∈ stabilizerSlice2 w.toLocalExpansionData (X k) := fun k =>
    (hcone k).coneSum (s := Finset.univ) (u := fun τ' => (J k τ').Y (fun o => midResidues m0 (M k) (X k o)))
      (fun τ' _ => ⟨((J k τ').fix _ (hmid k)).mono (fun o o' h => congrArg (midResidues m0 (M k)) h), (J k τ').outputNode _ (hmid k)⟩)
  have hind : ∀ {Δ : κ → Type} (f : ∀ k, ResidueVector w.D q → Δ k), mutuallyIndep (fun k o => f k (X k o)) := fun f =>
    _root_.ZeroEstimates.mutuallyIndep.of_determinedBy hNondegAux (fun k o o' h => congrArg (f k) h)
  have hFamilyMem : ∀ {Δ : κ → Type} (f : ∀ k, ResidueVector w.D q → Δ k),
      partitionValue w.W (fun o k => f k (X k o)) = coneSum Finset.univ (fun k => partitionValue w.W (fun o => f k (X k o))) := fun f =>
    (box_sum_partition_element_joint w.toLocalExpansionData (V := fun k o => f k (X k o)) (hind f) (fun k => (hNondegAux.1 k).comp (f k))).symm
  rw [hFamilyMem (fun k x => highResidues (targetModulus k) (v' k) x), hFamilyMem (fun k x => lowOuterResidues m0 (M k) v₁ (targetModulus k) x),
    hFamilyMem (fun k x => outerResidues m0 (M k) (v₁ * v' k) x)]
  unfold Setup2.combinedApproximant Setup2.combinedConjugateBoxSum
  have hT := fun k => hBoxMem k (highResidues (targetModulus k) (v' k))
  have hC := fun k => hBoxMem k (lowOuterResidues m0 (M k) v₁ (targetModulus k))
  have hR := fun k => hBoxMem k (outerResidues m0 (M k) (v₁ * v' k))
  have hBoxT := fun k => (hcone k).box _ (hfb k) _ (hT k)
  have hBoxPairing := fun k => (hcone k).box _ (hLowMem k) _ (hBoxT k)
  rw [box_sum_box_add_comm w.toLocalExpansionData hNondegAux _ _ hfb hT, box_sum_box_add_comm w.toLocalExpansionData hNondegAux _ _ hLowMem hBoxT,
    box_sum_box_add_comm w.toLocalExpansionData hNondegAux _ _ hBoxPairing hC, box_sum_box_add_comm w.toLocalExpansionData hNondegAux _ _ hfm hR]
  have hsq := box_sum_dist_sq_eq_sum w.toLocalExpansionData hNondegAux _ _ (fun k => (hcone k).box _ (hBoxPairing k) _ (hC k))
    (fun k => (hcone k).box _ (hfm k) _ (hR k))
  have hk := fun k => hDistBound20 k (X k) (hNondegEach k)
  rcases isEmpty_or_nonempty κ with he | hNonzero
  · have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hsq.trans (by simp))
    rw [h0]; simp
  · obtain ⟨k₀⟩ := hNonzero
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle := hsq.le.trans (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card κ * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card κ) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end ZeroEstimates.Field.Quantitative2
