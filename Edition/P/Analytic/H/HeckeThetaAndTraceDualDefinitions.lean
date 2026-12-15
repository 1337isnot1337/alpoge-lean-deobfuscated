/- Reading edition
Defines real-place sign products, archimedean gamma factors, weighted norm series over a
fundamental cone, trace duals, normalized finite Fourier transforms and weighted theta
series.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

noncomputable def realPlaceSignProduct (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) : ℂ :=
  ∏ v ∈ A, complexSign (embedding_of_isReal v.2 x)

noncomputable def archimedeanGammaFactor (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - A.card) * Gammaℝ (s + 1) ^ A.card * Gammaℂ s ^ nrComplexPlaces K

noncomputable def weightedConeSeries (S : Set K) (W : K → ℂ) (s : ℂ) : ℂ :=
  ∑' x : {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
    W x * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) ^ (-s)

def traceDual2 (S : Set K) : Set K :=
  {b | ∀ a ∈ S, ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z}

noncomputable def normalizedFourierTransform (Λ M : AddSubgroup K) (w : K → ℂ) (b : K) : ℂ :=
  (Nat.card (Λ ⧸ M.addSubgroupOf Λ) : ℂ)⁻¹ *
    ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, w ((Quotient.out r : Λ) : K) *
      exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * b) : ℚ) : ℂ))

noncomputable def thetaSeries2 (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) : ℂ :=
  ∑' a : S, w a * (∏ v ∈ A, ((embedding_of_isReal v.2 (a : K) : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v (a : K) ^ 2 : ℝ) : ℂ))

end HeckeAnalysis

end Deduction2
