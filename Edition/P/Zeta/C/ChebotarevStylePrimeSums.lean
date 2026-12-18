/- Reading edition
Defines weighted prime power sums over group elements `c` with `c ^ j = σ`, a
Chebotarev-type error hypothesis with exponent 9/10, jump counting and step constancy for
grid functions, and prime correlation functionals of profiles, including a single-prime
correlation with no weight function.
-/

module

public import P.Zeta.P.PrimeShiftCorrelationEstimates

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def primePowerSum (sh : G → ℕ → ℝ) (K₀ : ℕ) (σ : G) (ξ : ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊ξ⌋₊ with p.Prime ∧ K₀ < p,
    ∑ j ∈ Finset.Icc 1 ⌊ξ⌋₊ with ((p : ℝ) ^ j ≤ ξ),
      Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = σ), sh c p

def ChebotarevEquidistributed (sh : G → ℕ → ℝ) : Prop :=
  ∀ K₀ : ℕ, ∃ C : ℝ, ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ →
    |primePowerSum sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ)

open Classical in
def jumpCount (η' : ℝ) (f : ℝ → ℝ) (k₀ k₁ : ℤ) : ℕ :=
  ((Finset.Ico k₀ k₁).filter fun k : ℤ => f (k * η') ≠ f ((k + 1) * η')).card

def IsStepConstant (η' : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, f u = f (η' * ⌊u / η'⌋)

def primeCorrelation (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p,
    ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)

def singlePrimeCorrelation (P : ℕ) (φ : G) (Z U : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊Z⌋₊ with ((P : ℝ) ^ k ≤ Z), ∑ τ : G,
    ∫ u in (0 : ℝ)..U, f τ (u - k * Real.log P) * f (φ ^ k * τ) u * Real.exp (-u)

end ZetaTheory
