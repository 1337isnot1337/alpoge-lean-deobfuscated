/- Reading edition
Defines local and finite sieve densities and squarefree prime argument counts, then states
their limiting relationship assuming prime distribution in arithmetic progressions and an
exceptional count bound.
-/

module
public import P.Arithmetic.S.SquarefreePrimeSieveHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

def PrimeNumberTheoremInProgressions : Prop :=
  ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
    Filter.Tendsto (fun X : ℕ => ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % q = a % q}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (1 / (q.totient : ℝ)))

def sieveDensity (f : ℤ[X]) (z : ℕ) : ℝ := ((admissibleResidues f z).card : ℝ) / (sieveModulus z).totient

def goodResidueCount (f : ℤ[X]) (l : ℕ) : ℕ :=
  {a ∈ Finset.range (l ^ 2) | (a : ℕ).Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}.card

open scoped Classical in
def squarefreePrimeValueCount (f : ℤ[X]) (X : ℕ) : ℕ :=
  {p ∈ Finset.range (X + 1) | p.Prime ∧ Squarefree (f.eval ((p : ℕ) : ℤ))}.card

def SieveDensityProductFormula : Prop :=
  ∀ (f : ℤ[X]) (z : ℕ),
    sieveDensity f z = ∏ l ∈ Finset.range (z + 1) with l.Prime, (goodResidueCount f l : ℝ) / (l ^ 2).totient

def SievedPrimeDensityLimit : Prop :=
  PrimeNumberTheoremInProgressions → ∀ (f : ℤ[X]) (z : ℕ),
    Filter.Tendsto (fun X : ℕ =>
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (sieveDensity f z))

def SquarefreePrimeDensityLimit : Prop :=
  PrimeNumberTheoremInProgressions → ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (squarefreeValueCount2 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ c : ℝ, Filter.Tendsto (sieveDensity f) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun X : ℕ => (squarefreePrimeValueCount f X : ℝ) * Real.log X / X) Filter.atTop (nhds c)

end ArithmeticCore.PolynomialValues2
