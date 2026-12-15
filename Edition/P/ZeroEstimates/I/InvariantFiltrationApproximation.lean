/- Reading edition
Constructs a finite degree Frobenius projective filtration with stabilizer invariant
generic fibres and approximation estimates under interlacing and auxiliary profile gap
conditions.
-/

module
public import P.ZeroEstimates.P.ProjectiveFrameGramBounds
public import P.ZeroEstimates.F.FibreInterpolationGramEstimates
public import P.ZeroEstimates.A.AveragedProjectiveFiltrationAssembly
public import P.ZeroEstimates.N.NormalizedStepFiltrationEstimates
public import P.ZeroEstimates.P.ProfileGapLocalPairingBounds
public import P.ZeroEstimates.M.MeasurableProfileGapApproximation
public import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
public import P.ZeroEstimates.P.PartitionedFiltrationConstructionAndDegree
public import P.ZeroEstimates.F.FinePartitionFiberDistanceAndSignedBound
public import P.ZeroEstimates.F.FiltrationGramPairingLowerBound
public import P.ZeroEstimates.P.PartitionedFiltrationScoreLowerBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

variable {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

theorem exists_cone_section (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleWindow p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    {δ : ℝ} (hδ : 0 < δ) (upperWeights lowerWeights ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (lowerWeights j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleWindow p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleWindow p, C m μ < A m μ → lowerWeights j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleWindow p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleWindow p, lowerWeights j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ lowerWeights j m μ) :
    ∃ η : FrobeniusProjectiveFiltration p W.M, η.HasFiniteDegree2 ∧
      (∀ s : OnePoint (PrimeFieldClosure p), Invariant2 (pair2 E₁ E₂) (η.eval2 s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.eval2 (embed2 (K := PrimeFieldClosure p) p s)) (pairedCone S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * blockMinGram p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), IsDecreasingProfile n a → IsDecreasingProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : SampleDomain → ZMod (p ^ n)),
        IsAdaptedProjectiveBasis E₁ E₂ v L L' →
        blockMinGram p n (a + c) C + ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (A m - C m)) -
            δ * (√(blockMinGram p n a a) + √(blockMinGram p n c c)) ≤
          pairing2 (ProjectiveFiltration.constantLift _ (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L')) η) ∧
      (∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η) ∧
      (∀ B : SignedDigitExpansion, -mass2 p n A - mass2 p n C - δ ≤ pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) η) ∧
      η.degree4 ≤ ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (indexMap9 : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → SampleDomain → ZMod (p ^ n)), (∀ v ∈ N, IsAdaptedProjectiveBasis E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (blockMinGram p n (upperWeights (indexMap9 v) + lowerWeights (indexMap9 v)) C +
            ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (lowerWeights (indexMap9 v) m + ρ (indexMap9 v) m)) (ZeroEstimates.cut2 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (ρ (indexMap9 v) m)) (ZeroEstimates.cut2 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p - N.card * δ ≤
        ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p))
          (fun v => layeredDigitSum S n (upperWeights (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) (L (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) ⊞₂
            layeredDigitSum S n (lowerWeights (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) (L' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) η := by
  classical
  obtain ⟨δ₁, hδ₁, H₁⟩ := ProjectiveApproximation.exists_delta_fiber_dist_le S hW hN' hA hC hAC hE upperWeights lowerWeights ρ haJ hLowerWeights hρ hLowerAddRhoLeUpper hRhoCases hδ
  obtain ⟨δ₂, hδ₂, H₂⟩ := ProjectiveApproximation.cone_filtration_gram_ge S hW hN' hA hC hAC hE upperWeights lowerWeights ρ haJ hLowerWeights hρ hLowerAddRhoLeUpper hRhoCases hδ
  obtain ⟨δ₃, hDelta3Pos, H₃⟩ := ProjectiveApproximation.exists_delta_gram_ge_neg_mass S hW hN' hA hC hAC hE upperWeights lowerWeights ρ haJ hLowerWeights hρ hLowerAddRhoLeUpper hRhoCases hδ
  obtain ⟨delta4, hDelta4Pos, H₄⟩ := ProjectiveApproximation.windowPartition_pairing_lower_bound S hW hN' hA hC hAC hE upperWeights lowerWeights ρ haJ hLowerWeights hρ hLowerAddRhoLeUpper hRhoCases hδ
  have hMinPos : 0 < min (min δ₁ δ₂) (min δ₃ delta4) := lt_min (lt_min hδ₁ hδ₂) (lt_min hDelta3Pos hDelta4Pos)
  obtain ⟨ι, hι, U, hU⟩ := ProjectiveApproximation.exists_fine_window_partition (p := p) hW hMinPos (ProjectiveApproximation.windowProfileFamily p n A C ρ) (ProjectiveApproximation.windowProfile_measurable_bounded hW hA hC ρ hρ)
  have h1 : min (min δ₁ δ₂) (min δ₃ delta4) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (min δ₃ delta4) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (min δ₃ delta4) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min (min δ₁ δ₂) (min δ₃ delta4) ≤ delta4 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨ProjectiveApproximation.partitionConeFiltration S n N' U A C E₁ E₂,
    ProjectiveApproximation.partitionCone_hasFiniteDegree S hW hN' hA hC hAC hE upperWeights lowerWeights ρ haJ hLowerWeights hρ hLowerAddRhoLeUpper hRhoCases hU,
    ProjectiveApproximation.partitionCone_fiber_fixed S hW hN' hA hC hAC hE upperWeights lowerWeights ρ haJ hLowerWeights hρ hLowerAddRhoLeUpper hRhoCases hU,
    H₁ _ hMinPos h1 ι U hU, H₂ _ hMinPos h2 ι U hU,
    ProjectiveApproximation.partitionCone_gram_nonneg_of_fixed S hW hN' hA hC hAC hE upperWeights lowerWeights ρ haJ hLowerWeights hρ hLowerAddRhoLeUpper hRhoCases hU,
    H₃ _ hMinPos h3 ι U hU,
    ProjectiveApproximation.partitionCone_degree_le_integral S hW hN' hA hC hAC hE upperWeights lowerWeights ρ haJ hLowerWeights hρ hLowerAddRhoLeUpper hRhoCases hU,
    H₄ _ hMinPos h4 ι U hU⟩

end ZeroEstimates.Cone
