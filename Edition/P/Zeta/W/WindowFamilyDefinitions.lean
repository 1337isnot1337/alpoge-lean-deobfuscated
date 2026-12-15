/- Reading edition
Defines the scale window as a union of consecutive shells and the window family obtained
by combining placed modular families with a truncated power span.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FilterGridLiftsAndWindowWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowFamilyDefs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

def scaleWindow (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) : Set ℝ := ⋃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), g.schemeTensor i

variable {w : ZeroEstimates.Setup2}

def windowFamily {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {i₀ kl logTwoSteps κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (hVanishingWeights2 : ∀ i, w.VanishingWeights sc (Q' i) (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1))) (ϖ : ℝ≥0) (R' : ℕ) :
    StructuralData w (ResidueBox (κ := κ) Q') :=
  TransferCertificate.cutOutInWeight (5 * m) (combineNodes ϖ R' (placeModFamily (κ := κ) hVanishingWeights2))

end ZetaTheory.Filter.WindowFamilyDefs
