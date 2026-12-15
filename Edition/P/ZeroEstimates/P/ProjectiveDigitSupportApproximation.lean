/- Reading edition
Defines a digit-compressed weighted-support model for projective profile pairs, verifies
admissibility and stabilizer invariance of layered digit sums, and proves controlled
approximation between projective layered pairs and their weighted-support models.
-/

module
public import P.ZeroEstimates.P.ProjectiveFrameMatrixDigitCompatibility
public import P.ZeroEstimates.D.DigitSumApproximationAndEvenMoments
public import P.PrimeCoordinates.P.PrefixPartitionSumEstimates
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ConeSlice
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

def projectiveLayerSum (D : WeightedSupportSystem W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  coneSum (Finset.range n) (fun i => D.digitPartition (ZeroEstimates.cut2 p (a i)) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) ⊞₂
    coneSum (Finset.range n) fun i => D.digitPartition (ZeroEstimates.cut2 p (c i)) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)

theorem admissible_cut_out {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (i : ℕ) : isAdmissibleWeight p (ZeroEstimates.cut2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold ZeroEstimates.cut2
  by_cases h : μ ∈ admissibleWindow p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; exact zero_le

variable [W.IsDense] (S : Scheme2 D)

theorem reduce_self {n : ℕ} (E : SampleDomain → ZMod (p ^ n)) : reduce2 p n ∘ E = E := by
  funext ω
  simp [reduce2, ZMod.natCast_zmod_val]

theorem fixedByStabilizer_layeredDigitSum {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    Invariant2 E (layeredDigitSum S n a E) := by
  have h := (layered_digit_sum_truncate S ha le_rfl hE).1
  rwa [reduce_self] at h

theorem controlledApprox_projectiveLayerSum {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile (n + 1) c)
    {E₁ E₂ : SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    PrimeCoordinates.ControlledApprox (familyPrefixPartitionSum W (n + 1) ![E₁, E₂]) (pairedCone S (n + 1) a c E₁ E₂ v) (projectiveLayerSum D (n + 1) a c E₁ E₂ v) := by
  have hPairNondegenerate : Uniform2 fun ω α => ![E₁, E₂] α ω := Uniform2.fin_two_of_pair hE
  have hl := (nondegenerate_shear (p := p) hE v).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.hScaledBound8
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => ZeroEstimates.cut2 p (a i), fun i => ZeroEstimates.cut2 p (c i)]
  let x : Fin 2 → W.M.F := ![layeredDigitSum S (n + 1) a (projectiveForm E₁ E₂ v), layeredDigitSum S (n + 1) c (projectiveCompanion E₁ E₂ v)]
  have hγ : ∀ α i, isAdmissibleWeight p (γ α i) := by
    intro α i
    fin_cases α
    · exact admissible_cut_out ha i
    · exact admissible_cut_out hc i
  have hx : ∀ α, Invariant2 (ratio_scalar_descends (projectiveMatrix2 (n + 1) v α) ![E₁, E₂]) (x α) := by
    intro α
    fin_cases α
    · simpa [x, projectiveMatrix_row0_apply] using fixedByStabilizer_layeredDigitSum S ha hl.toPaired
    · simpa [x, projectiveMatrix_row1_apply] using fixedByStabilizer_layeredDigitSum S hc hl.snd
  have hCoordProperty : ∀ α, PrimeCoordinates.ControlledApprox (prefixPartitionSum W (n + 1) (ratio_scalar_descends (projectiveMatrix2 (n + 1) v α) ![E₁, E₂])) (x α)
      (weighted_digit_sum_mem D (n + 1) (γ α) (ratio_scalar_descends (projectiveMatrix2 (n + 1) v α) ![E₁, E₂])) := by
    intro α
    fin_cases α
    · simpa [x, γ, projectiveMatrix_row0_apply] using cone_construction_compatible S ha hl.toPaired
    · simpa [x, γ, projectiveMatrix_row1_apply] using cone_construction_compatible S hc hl.snd
  have key := chart2 hPairNondegenerate (projectiveMatrix2 (n + 1) v) (projectiveMatrix_isUnit _ v) γ hγ x hx hCoordProperty hp
  rw [DigitPartitions.finsetBoxSum_split_pair, DigitPartitions.finsetBoxSum_split_pair] at key
  simpa [x, γ, pairedCone, component2, projectiveLayerSum, digitLinearCombination_row0 (Nat.succ_pos n),
    digitLinearCombination_row1 (Nat.succ_pos n)] using key

end ZeroEstimates.Cone.ConeSlice
