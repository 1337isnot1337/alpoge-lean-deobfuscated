/- Reading edition
Defines logarithmic place coordinates from the unit log space, a fundamental domain of the
unit lattice, a theta average over that domain, and the shifted exponents and integrand
used for Hecke L-functions.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
noncomputable def logPlaceCoord (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  if h : v = w₀ then -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w else 2 * y ⟨v, h⟩ / v.mult

noncomputable def expLogPlaceCoord (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  Real.exp (logPlaceCoord y v)

variable (K) in
open scoped Classical in
noncomputable def unitLatticeFundamentalDomain : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

open scoped Classical in
noncomputable def averagedThetaSeries (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) : ℂ :=
  ∫ y in unitLatticeFundamentalDomain K, ((∏ v ∈ A, Real.exp (logPlaceCoord y v.1 / 2) : ℝ) : ℂ) *
    thetaSeries2 S w A (fun v ↦ t * expLogPlaceCoord y v)

variable (K) in
open scoped Classical in
noncomputable def thetaConstantTerm (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal}) : ℂ :=
  if A = ∅ then w 0 * ((volume (unitLatticeFundamentalDomain K)).toReal : ℂ) else 0

variable (K) in
noncomputable def shiftedSignExponent (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  (Module.finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2

variable (K) in
noncomputable def criticalSignShift (A : Finset {v : InfinitePlace K // v.IsReal}) : ℝ :=
  (Module.finrank ℚ K : ℝ) / 2 + A.card

open scoped Classical in
noncomputable def thetaMellinIntegrand (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) : ℂ :=
  ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
    ((Real.exp (-(Real.pi * ∑ v, (v.mult : ℝ) * Real.exp (x v) * v a ^ 2)) : ℝ) : ℂ) *
    exp (∑ v, ((v.mult : ℂ) * s / 2 + (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) * (x v : ℂ))

end HeckeAnalysis

end Deduction2
