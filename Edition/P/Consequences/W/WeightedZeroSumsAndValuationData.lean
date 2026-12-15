/- Reading edition
Defines weighted zero-sum estimates, valuation sizes, local pair scores and counting
conditions, together with a number field construction and its associated height budget.
-/

module
public import P.Consequences.T.TorusEigenfunctionMomentBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.TorusEigenfunctions
open Finset NumberField IsDedekindDomain

section SimultaneousPointSpecialization
variable {K ι : Type} [Fintype ι]

def mass2 (b : K → ℝ) (Y : Finset K) : ℝ := ∑ u ∈ Y, b u ^ 2

def totalMass (b : ι → K → ℝ) (Y : Finset K) : ℝ := ∑ i, mass2 (b i) Y

def productWeightSum (b : ι → K → ℝ) (Z : Finset (ι → K)) : ℝ := ∑ z ∈ Z, ∏ i, b i (z i)

def IsNormalizedWeightFamily (A : Finset K) (b : ι → K → ℝ) : Prop := ∀ i, (∀ u, 0 ≤ b i u) ∧ mass2 (b i) A ≤ 1

def WeightedTupleBound (A : Finset K) (Z : Finset (ι → K)) (L : ℝ) : Prop :=
  ∀ b : ι → K → ℝ, (∀ i u, 0 ≤ b i u) → productWeightSum b Z ≤ L * ∏ i, √(mass2 (b i) A)

variable [AddCommGroup K]

def IsZeroSumFamily (A : Finset K) (Z : Finset (ι → K)) : Prop := ∀ z ∈ Z, (∀ i, z i ∈ A) ∧ ∑ i, z i = 0

def UniformCoordinateBounds (n : ℕ) (A : Finset K) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ Z : Finset (ι → K), IsZeroSumFamily A Z → WeightedTupleBound A Z M

open Classical in
def weightedFiberSum (A : Finset K) (b : ι → K → ℝ) (s : K) : ℝ :=
  productWeightSum b {x ∈ Fintype.piFinset fun _ => A | ∑ i, x i = s}

def NoVanishingSubsum2 (l : ℕ) (z : ι → K) : Prop := ∀ τ : Finset ι, #τ = l → ∑ i ∈ τ, z i ≠ 0

end SimultaneousPointSpecialization

def weightedCutDistance {α C : Type} [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (u u' : α) : ℝ := ∑ c with χ c u ≠ χ c u', ω c

def fourierCoeff (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
  f x y * Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1 * x + ξ.2 * y)))

variable {K : Type} [Field K]

def valuationOrder2 (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)

def localPairScore (v : Valuation K (WithZero (Multiplicative ℤ))) (t t' : K) : ℤ :=
  max 0 (max (valuationOrder2 v (t - 1)) (valuationOrder2 v (t' - 1)))

structure ValuationData (K : Type) [Field K] : Type 1 where
  P : Type
  [fintype : Fintype P]
  val : P → Valuation K (WithZero (Multiplicative ℤ))
  w : P → ℝ
  w_nonneg : ∀ p, 0 ≤ w p
  unitPairEndomorphism : K →+* K
  Γ : Set K
  mulFrobeniusEqOne : ∀ u ∈ Γ, u * unitPairEndomorphism u = 1
  div_mem : ∀ u ∈ Γ, ∀ u' ∈ Γ, u / u' ∈ Γ

attribute [instance] ValuationData.fintype

namespace ValuationData
variable (X : ValuationData K)

def size (u : K) : ℝ := ∑ p, (|valuationOrder2 (X.val p) u| : ℤ) * X.w p

def tupleSize {ι : Type} [Fintype ι] (z : ι → K) : ℝ := ∑ i, X.size (z i)

def relativeTupleSize {ι : Type} [Fintype ι] (o : K) (z : ι → K) : ℝ := ∑ i, X.size (z i / o)

open Classical in
def adjustedLocalPairScore (S : Finset X.P) (σ u : K) (p : X.P) : ℤ :=
  localPairScore (X.val p) (u / σ) (u * X.unitPairEndomorphism σ) -
    if p ∉ S ∧ valuationOrder2 (X.val p) σ = 0 ∧ valuationOrder2 (X.val p) (X.unitPairEndomorphism σ) = 0 ∧
      (valuationOrder2 (X.val p) u ≠ 0 ∨ localPairScore (X.val p) (u / σ) (u * X.unitPairEndomorphism σ) ≠ 0) then 1 else 0

def weightedPairScore (S : Finset X.P) (σ u : K) : ℝ := ∑ p, X.adjustedLocalPairScore S σ u p * X.w p

open Classical in
def commonSupportWeightOutside {ι : Type} (S : Finset X.P) (I : Finset ι) (z : ι → K) : ℝ :=
  ∑ p with p ∉ S ∧ ∀ i ∈ I, valuationOrder2 (X.val p) (z i) ≠ 0, X.w p

def sizeWindow (A : Finset K) (r : ℕ) (V : ℝ) : Finset K := {u ∈ A | V ≤ r * X.size u ∧ X.size u < 2 * V}

def UniformCountingBounds2 (q B : ℕ) : Prop := (∀ U : Finset K, (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ q) → #U ≤ B) ∧
  ∀ (V : ℝ) (S : Finset X.P) (ι : Type) (τ : Finset ι) (z : ι → K) (U : Finset K), 1 ≤ V → ∑ p ∈ S, X.w p ≤ q * V →
    #τ ≤ q → (∀ i ∈ τ, z i ∈ X.Γ ∧ X.size (z i) ≤ 2 * V) → ∑ i ∈ τ, z i ≠ 0 →
    (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ 2 * V ∧ (u = ∑ i ∈ τ, z i ∨ V ≤ q * X.weightedPairScore S (∑ i ∈ τ, z i) u)) → #U ≤ B

structure CoordinateBoundHypotheses (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where
  mem : ∀ u ∈ A, u ∈ X.Γ
  neg : ∀ u ∈ A, -u ∈ A
  two_le : 2 ≤ l
  bound : UniformCoordinateBounds (2 * l) A M
  lower : UniformCoordinateBounds (2 * l - 2) A M₀
  unmatched_card_bound_of_mixing : X.UniformCountingBounds2 q B

end ValuationData

def AdmissibleParameters (n ρ r t q : ℕ) : Prop := 0 < ρ ∧ 4 * ρ * n ^ 5 * 2 ^ n ≤ r ∧ 0 < t ∧ 2 * n * t ^ 2 ≤ q ∧ r ≤ q

def massErrorBound (n r t B : ℕ) (M M₀ : ℝ) : ℝ := 2 * n ^ 3 * r / t * M + n ^ 3 * 2 ^ n * √(B * M₀ * M)

def logNorm2 [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm p.asIdeal)

def numberFieldValuationData [NumberField K] (unitPairEndomorphism : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) : ValuationData K where
  P := Q
  val p := p.1.valuation K
  w p := logNorm2 p.1
  w_nonneg _ := Real.log_natCast_nonneg _
  unitPairEndomorphism := unitPairEndomorphism
  Γ := {u | u * unitPairEndomorphism u = 1 ∧ (∀ v : InfinitePlace K, v u = 1) ∧ ∀ p ∉ Q, p.valuation K u = 1}
  mulFrobeniusEqOne _ h := h.1
  div_mem u h u' h' := ⟨by rw [map_div₀, div_mul_div_comm, h.1, h'.1, div_one],
    fun v => by rw [map_div₀, h.2.1, h'.2.1, div_one], fun p hp => by rw [map_div₀, h.2.2 p hp, h'.2.2 p hp, div_one]⟩

open Classical in
def LocalPairSumBound [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) (E : ℝ) : Prop :=
  ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1) →
    ∑ p ∈ Q, ((∑ j, localPairScore (p.valuation K) (t j) (a * t j)) - if p.valuation K s ≠ 1 ∨ ∃ j,
      p.valuation K (t j) ≠ 1 ∨ localPairScore (p.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) * logNorm2 p ≤ E

def pairHeightBudget [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) : ℝ := Height.logHeight₁ s + Height.logHeight₁ a +
  ∑ j, (Height.logHeight₁ (t j) + Height.logHeight₁ (t j - 1) + Height.logHeight₁ (a * t j - 1))

end ArithmeticResults.TorusEigenfunctions
