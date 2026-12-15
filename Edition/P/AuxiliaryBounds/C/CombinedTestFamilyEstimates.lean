/- Reading edition
Packages two test family estimates for paired residue coordinates together with a lower
bound outside an excluded set, forming the combined estimate needed for later pairing
arguments.
-/

module
public import P.AuxiliaryBounds.M.ModelIntegralProfileIdentities
public import P.AuxiliaryBounds.C.ConeFrobeniusFiltrationConstruction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)

structure FrobeniusFiltrationApproximation (n : ℕ) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : FrobeniusProjectiveFiltration p W.M
  hasFiniteDegree : η.HasFiniteDegree2
  fiber_bounded : ∀ s : OnePoint (PrimeFieldClosure p), Invariant2 (pair2 E₁ E₂) (η.eval2 s)
  dist_le4 : ∀ s : OnePoint (ZMod p), dist (η.eval2 (embed2 (K := PrimeFieldClosure p) p s)) (pairedCone system n A C E₁ E₂ s) ≤ ε
  pairBound3 : ∀ (a c : ℕ → ℝ → ℝ≥0), IsDecreasingProfile n a → IsDecreasingProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : SampleDomain → ZMod (p ^ n)),
    IsAdaptedProjectiveBasis E₁ E₂ v L L' →
    blockMinGram p n (a + c) C + ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (A m - C m)) -
        δ * (√(blockMinGram p n a a) + √(blockMinGram p n c c)) ≤
      pairing2 (ProjectiveFiltration.constantLift _ (layeredDigitSum system n a L ⊞₂ layeredDigitSum system n c L')) η
  pos : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η
  neg : ∀ B : SignedDigitExpansion, -mass2 p n A - mass2 p n C - δ ≤ pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) η
  hMomentLe2 : η.degree4 ≤ ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p

structure CombinedTestEstimate (n : ℕ) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : FrobeniusFiltrationApproximation system n firstCoord secondCoord (pS t lam e om n) (qStep t lam e om n) ε₁ δ
  b : FrobeniusFiltrationApproximation system n firstCoord secondCoord (boundedXProfile t lam e om) (sideLengthProfile e om) ε₁ δ
  upperRay : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : SampleDomain → ZMod (p ^ n), IsAdaptedProjectiveBasis firstCoord secondCoord s L L' →
    t * shiftedProfile p t lam e om n (scaleProfile t lam e om n) (lowerStageProfile t lam e om n) - t * ε₁ ≤
      ProjectiveFiltration.filtrationScore {embed2 (K := PrimeFieldClosure p) p s}
        (fun _ => t.toNNReal • (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L')) β.η
  disjoint_extension : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → SampleDomain → ZMod (p ^ n), (∀ v ∈ N, IsAdaptedProjectiveBasis firstCoord secondCoord v (L v) (L' v)) →
    lam * (blockMinGram p n (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) (pS t lam e om n) +
        blockMinGram p n (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) (qStep t lam e om n) - ε₁) ≤
      ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p))
        (fun v => t.toNNReal • (layeredDigitSum system n (rStep t lam e om n) (L (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) ⊞₂
          layeredDigitSum system n (sStep t lam e om n) (L' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))) β.η
  hDisjointFamily : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → SampleDomain → ZMod (p ^ n), (∀ v ∈ N, IsAdaptedProjectiveBasis firstCoord secondCoord v (L v) (L' v)) →
    lam * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om) +
        ExceptionRate.exceptionRateNNReal e * (mass2 p n (boundedXProfile t lam e om) + mass2 p n (sideLengthProfile e om)) - ε₁) ≤
      ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p))
        (fun v => t.toNNReal • (layeredDigitSum system n (truncatedProfile om n) (L (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) ⊞₂
          layeredDigitSum system n om (L' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))) b.η

end ZeroEstimates
