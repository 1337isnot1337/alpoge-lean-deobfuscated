/- Reading edition
Defines a weighted sum pairing a count profile with its Frobenius translate shifted by
multiples of the orbit step, weighted by band widths and exponential band scales.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ZeroDensityData2

variable (E : ZeroDensityData2 L)

def weightedShiftCorrelation (f : DepthProfile L) : ℝ :=
  ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7,
    ∑ k ∈ (Finset.Icc 1 E.index7).filter (fun k => j + k * E.m₁ < E.index7),
      E.bandWidth * E.bandScale j * (f (E.Frame2 ^ k * τ) j : ℝ) * f τ (j + k * E.m₁)

end ZeroDensityData2

end ZetaTheory
