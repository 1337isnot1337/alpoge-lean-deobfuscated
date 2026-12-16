/- Reading edition
Defines prime weightings with logarithmic caps, window conventions, decreasing profiles,
layered digit sums, digit cones at good primes and rational approximant families whose
reductions stay near these cones for most primes.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.AuxiliaryBounds.D.DenseCorePushforward
public import P.AuxiliaryBounds.W.WeightedSupportSystemLinearity
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition
public import P.AuxiliaryBounds.W.WindowWeightLevelSchemes

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def StandardWindowConventions : Prop :=
  (∀ p : ℕ, AuxiliaryTheory.CoordinateModels.admissibleInterval p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), AuxiliaryTheory.PrimeCoordinates.WindowBounds p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ AuxiliaryTheory.PrimeCoordinates.lo η l ∧ AuxiliaryTheory.PrimeCoordinates.hi2 η l ≤ p

def PlaceBoundByCenteredReduction (A : ArithmeticModel) : Prop :=
  ∀ (P : Nat.Primes) (y z : A.M.F), (Set.range z.step).Finite → (∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) →
    (A.pl P).b y ((A.pl P).nu2 z) ≤ pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2

def FiltrationPreservesJoins (A : ArithmeticModel) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.basicSubs, ∀ U' ∈ A.basicSubs, A.placeImage ℓ (U ⊔ U') = A.placeImage ℓ U ⊔ A.placeImage ℓ U'

def cut2 (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (AuxiliaryTheory.CoordinateModels.admissibleInterval p).indicator γ

def IsDecreasingProfile (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

def glue2 (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

def layeredDigitSum {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) : W.M.F :=
  coneSum (Finset.range n) fun m => S.G (cut2 p (a m - a (m + 1))) n (m + 1) E

def foldToWindow (Q : ℕ) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := ∑' i : ℤ, γ (μ * (Q : ℝ) ^ i)

def IsApproximateReduction {m : ℕ} [NeZero m] (τ : ℝ) (E : SampleDomain → ZMod m) (V : SampleDomain → ℤ) : Prop :=
  Uniform2 E ∧ prob (fun ω => E ω ≠ project2 m V ω) ≤ τ

def primesUpTo3 (x : ℝ) : Finset Nat.Primes := (Finset.range (⌊x⌋₊ + 1)).subtype Nat.Prime

def primesBetween (x y : ℝ) : Finset Nat.Primes := (primesUpTo3 y).filter fun P => x ≤ (P : ℝ)

open Classical in
def ForMostPrimesByLogWeight (x y ε : ℝ) (Q : Nat.Primes → Prop) : Prop :=
  ∑ P ∈ (primesBetween x y).filter (fun P => ¬ Q P), Real.log P ≤ ε * ∑ P ∈ primesBetween x y, Real.log P

def singleLayerProfile (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure PrimeWeights2 where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  lambda_pos2 : 0 < Λ
  primeGe : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  weightSum3 : ∑ P ∈ S, w P = 1
  hWeightLeLogDiv : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace PrimeWeights2

def SupportedIn (ω : PrimeWeights2) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

def InDyadicRange (ω : PrimeWeights2) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
def ForMostGoodPrimes (ω : PrimeWeights2) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end PrimeWeights2

structure Setup2 where
  A : ArithmeticModel
  d : DegreeTheory A
  additionLawsExistIff : d.DegreeEstimates 2000
  exact : FiltrationPreservesJoins A
  uniform_zilber_pink_of_reduction : StandardWindowConventions
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, WeightedSupportData (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → AuxiliaryTheory.CoordinateModels.Scheme2 (digits P)

namespace Setup2
variable (w : Setup2)

def cone2 (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : SampleDomain → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).shiftIncrement (layeredDigitSum (w.sys P h) n a E) else 0

def digitCone (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : SampleDomain → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).shiftIncrement ((w.digits P).digitCone (cut2 P γ) e)

def PathApproximation (x : w.A.M.F) (R B e : ℝ) : Prop := ∃ y, IsRat w.d y R B ∧ dist y x ≤ e

def EncodesPermutation (ω : PrimeWeights2) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) {q : ℕ} (X : SampleDomain → ZMod q) (x : w.A.M.F) (e τ ε : ℝ) :
    Prop :=
  ω.ForMostGoodPrimes ε fun P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ n), IsApproximateReduction τ E (lift2 X) → dist (w.A.restrictValue P x) (w.cone2 P n a E) ≤ e

structure RationalApproximantFamily (ω : PrimeWeights2) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (SampleDomain → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, Uniform2 X → (Y X).mean2 = 0
  fix : ∀ X, Uniform2 X → Invariant2 X (Y X)
  approx : ∀ X, Uniform2 X → w.PathApproximation (Y X) R B e
  names : ∀ X, Uniform2 X → w.EncodesPermutation ω n a X (Y X) e τ ε

end Setup2

end ZeroEstimates
