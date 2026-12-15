/- Reading edition
Defines growth and modulus constraints, admissible modular approximations to integer data,
and rational approximation conditions with weighted error bounds across primes.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def hKBound6 (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def tau2 (S : ℝ) : ℝ := S⁻¹ ^ 20

def GrowthScale (ω : PrimeWeights2) (S G : ℝ) : Prop :=
  100 ≤ S ∧ S ^ 50 ≤ G ∧ Real.log G ≤ S ∧ G ^ 1000 ≤ ω.Λ

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def Bounds5 {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → SampleDomain → ZMod m) (V : σ → SampleDomain → ℤ) : Prop :=
  Uniform2 (fun o α => E α o) ∧ ∀ α, prob (fun o => E α o ≠ project2 m (V α) o) ≤ τ

def ShiftChainCondition (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → ℤ) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, IsDecreasingProfile n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V

def SizeParams (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

namespace Setup2
variable (w : Setup2)

def coneSum2 (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  coneSum Finset.univ fun α => w.cone2 P n (a α) (E α)

def HasWeightedApproxAtRadius (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → ℤ) (R B e : ℝ) : Prop :=
  ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V →
        dist (w.A.restrictValue P y) (w.coneSum2 P n (a P) E) ≤ f P

def HasWeightedApprox (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → ℤ) (B e : ℝ) : Prop :=
  w.HasWeightedApproxAtRadius ω S n a V (S ^ 3) B e

def Has2 (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) :
    Prop :=
  ∀ X : (α : σ) → SampleDomain → ZMod (q α), Uniform2 (fun o α => X α o) → w.HasWeightedApprox ω S n a (fun α => lift2 (X α)) B e

end Setup2
end Family

end ZeroEstimates
