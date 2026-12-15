/- Reading edition
Defines residue filtrations from digit profiles, weighted approximation by rational
filtrations, profile reduction operations and an existence condition for profiles equal to
one on a prescribed interval.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Setup2
variable (w : Setup2)

def residueDigitFiltration (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : SampleDomain → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).shiftIncrement ((w.digits P).digitCone γ e)

def ApproximatesResidueDigits (ω : PrimeWeights2) (f : ℝ → ℝ≥0) {q : ℕ} (X : SampleDomain → ZMod q) (y : w.A.M.F) (δ τ ε : ℝ) : Prop :=
  ω.ForMostGoodPrimes ε fun P => ∀ e : SampleDomain → ZMod (P : ℕ), IsApproximateReduction τ e (lift2 X) → dist (w.A.restrictValue P y) (w.residueDigitFiltration P f e) ≤ δ

def HasRationalApprox (ω : PrimeWeights2) (f : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (R B δ τ ε : ℝ) : Prop :=
  ∀ X : SampleDomain → ZMod q, Uniform2 X → ∃ y, IsRat w.d y R B ∧ w.ApproximatesResidueDigits ω f X y δ τ ε

end Setup2

def IsProfileBetweenSlopes (k : ℕ) (f : ℝ → ℝ≥0) : Prop := ∀ μ : ℝ, f μ = 0 ∨ (2 * μ / k ≤ (f μ : ℝ) ∧ (f μ : ℝ) ≤ μ)

def scaledIdentityOnSupport (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => if f μ = 0 then 0 else Real.toNNReal μ / k


def reduceProfile (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

def DepthOnePlateauApproximation : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l : ℝ) (Y q : ℕ) [NeZero q],
    GrowthScale ω S G → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → ω.SupportedIn (l ^ c) (Real.exp L) →
    ω.InDyadicRange Y (S ^ c)⁻¹ → 100 * L ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G → l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y →
    SizeParams ω S 1 (fun _ : Unit => q) → Real.log q ≤ L →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) (fun _ => q) (l * L ^ c) (200 / S)

end ZeroEstimates
