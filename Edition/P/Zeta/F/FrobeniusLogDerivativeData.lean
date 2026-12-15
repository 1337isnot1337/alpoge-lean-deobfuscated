/- Reading edition
Defines prime-power Dirichlet terms weighted by log p and Frobenius-root sums, plus a
structure packaging entire nonvanishing functions with polynomial growth whose
log-derivatives reproduce these series.
-/

module

public import P.Zeta.P.PrimeShiftCorrelationEstimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace ZetaTheory

open Complex

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def frobeniusPowerTerm (sh : G → ℕ → ℝ) (σ : G) (s : ℂ) (pj : ℕ × ℕ) : ℂ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    (Real.log pj.1 * ∑ c with c ^ pj.2 = σ, sh c pj.1 : ℝ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s))
  else 0

structure LogDerivDecomposition (sh : G → ℕ → ℝ) where
  idx : Type
  [fin : Fintype idx]
  fn : idx → ℂ → ℂ
  coef : G → idx → ℂ
  C : ℝ
  B : ℝ
  hDifferentiable : ∀ k, Differentiable ℂ (fn k)
  hNonvanish : ∀ k s, 1 / 2 < s.re → fn k s ≠ 0
  upperBound6 : ∀ k s, 0 ≤ s.re → ‖fn k s‖ ≤ C * (1 + ‖s‖) ^ B
  lower : ∀ k (t : ℝ), 1 / C ≤ ‖fn k (2 + t * I)‖
  coefInv : ∀ σ k, coef σ⁻¹ k = starRingEnd ℂ (coef σ k)
  seriesHasSum : ∀ σ s, 1 < s.re → HasSum (frobeniusPowerTerm sh σ s)
    (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, coef σ k * (deriv (fn k) s / fn k s))

attribute [instance] LogDerivDecomposition.fin

noncomputable def LogDerivDecomposition.weightedZeroMultiplicity {sh : G → ℕ → ℝ} (D : LogDerivDecomposition sh) (γ : ℝ) (σ : G) : ℂ :=
  ∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) (1 / 2 + γ * I) : ℂ)

end ZetaTheory
