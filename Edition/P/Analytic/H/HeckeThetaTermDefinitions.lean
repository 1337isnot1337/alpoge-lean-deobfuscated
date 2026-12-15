/- Reading edition
Defines a Gaussian theta term for a number field element, weighted by real embeddings over
a set of real places, together with an exponential weight on the logarithmic unit space.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

noncomputable def gaussianTerm2 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) : ℂ :=
  (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2 : ℝ) : ℂ))

noncomputable def realPlaceExpFactor (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) : ℂ :=
  ((∏ v ∈ A, Real.exp (logPlaceCoord y v.1 / 2) : ℝ) : ℂ)

end HeckeAnalysis

end Deduction2
