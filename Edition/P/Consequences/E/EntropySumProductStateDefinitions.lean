/- Reading edition
Defines finitely supported distributions with probability, expectation, entropy and
conditional entropy, together with sum-product states carrying p-adic ball data,
potentials, split steps, stuck conditions and a local concentration conclusion.
-/

module
public import P.Consequences.N.NumberFieldSumProductStatements
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

structure FiniteDistribution (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ

namespace FiniteDistribution
variable {Ω Ω' α β γ : Type}

def IsProbability (μ : FiniteDistribution Ω) : Prop := (∀ ω, 0 ≤ μ.w ω) ∧ ∑ ω ∈ μ.supp, μ.w ω = 1

def hProb2 (μ : FiniteDistribution Ω) (E : Ω → Prop) : ℝ := ∑ ω ∈ μ.supp with E ω, μ.w ω

def expect2 (μ : FiniteDistribution Ω) (f : Ω → ℝ) : ℝ := ∑ ω ∈ μ.supp, μ.w ω * f ω

def partitionEntropy (μ : FiniteDistribution Ω) (X : Ω → α) : ℝ := ∑ x ∈ μ.supp.image X, negMulLog (μ.hProb2 fun ω => X ω = x)

def condEntropy (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.partitionEntropy (fun ω => (X ω, Y ω)) - μ.partitionEntropy Y

def uniform2 (s : Finset Ω) : FiniteDistribution Ω := ⟨s, fun _ => 1 / #s⟩

def abelianProd (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') : FiniteDistribution (Ω × Ω') := ⟨μ.supp ×ˢ ν.supp, fun p => μ.w p.1 * ν.w p.2⟩

def copyFiltration (μ : FiniteDistribution Ω) (W : Ω → γ) : FiniteDistribution (Ω × Ω) :=
  ⟨(μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2,
    fun p => μ.w p.1 * μ.w p.2 / μ.hProb2 fun ω => W ω = W p.1⟩

def IsDeterminedBy (μ : FiniteDistribution Ω) (Y : Ω → β) (X : Ω → α) : Prop :=
  ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → X ω = X ω'

end FiniteDistribution

section Field
variable {K : Type} [Field K] [NumberField K]

def valuationOrder2 (q : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ := -WithZero.log (q.valuation K x)

def logNorm2 (q : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm q.asIdeal)

def affineHeight2 (x : K) : ℝ := Height.logHeight₁ x / finrank ℚ K

def localBallFamily (P : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K) :
    HeightOneSpectrum (𝓞 K) → Set K :=
  fun q => if q ∈ P then {y | y = x ∨ n q ≤ valuationOrder2 q (y - x)} else ∅

variable (K) in
def archimedeanDyadicSetoid : Setoid K := Setoid.ker fun c : K => fun w : InfinitePlace K => ⌊Real.logb 2 (w c)⌋

end Field

structure SumProductState (K : Type) [Field K] [NumberField K] where
  A' : Finset K
  n : HeightOneSpectrum (𝓞 K) → ℤ
  lam : Setoid K
  mu : Setoid K
  F : Setoid (K × K)

namespace SumProductState
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
  (σ τ₁ τ₂ : SumProductState K)

def extendedGroupLaw : FiniteDistribution (K × K × K) := FiniteDistribution.uniform2 (σ.A' ×ˢ B ×ˢ C)

def transferCost : ℝ :=
  (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) +
    (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))

def distancePotential : ℝ :=
  (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) +
    (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) +
    (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
    (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
    (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))

def IsStandard : Prop := σ.A' ⊆ A ∧ σ.A'.Nonempty ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, σ.F.r (a, c) (a', c') → σ.mu.r c c') ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, a * c = a' * c' → σ.mu.r c c' → σ.F.r (a, c) (a', c')) ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, localBallFamily P σ.n a = localBallFamily P σ.n a' → σ.F.r (a, c) (a', c))

def ForwardStep : Prop := IsStandard P A C τ₁ ∧ (τ₂.A' = ∅ ∨ IsStandard P A C τ₂) ∧ Disjoint τ₁.A' τ₂.A' ∧ τ₁.A' ∪ τ₂.A' = σ.A' ∧
  ∀ τ ∈ [τ₁, τ₂], σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F

def mean2 (f : SumProductState K → ℝ) : ℝ := (#τ₁.A' / #σ.A' : ℝ) * f τ₁ + (#τ₂.A' / #σ.A' : ℝ) * f τ₂

def IsGoodSplit (ε : ℝ) : Prop := ForwardStep P A C σ τ₁ τ₂ ∧
  σ.transferCost P B C - mean2 σ τ₁ τ₂ (transferCost P B C) ≤ ε * (σ.distancePotential P B C - mean2 σ τ₁ τ₂ (distancePotential P B C)) ∧
  (mean2 σ τ₁ τ₂ (distancePotential P B C) < σ.distancePotential P B C ∨ τ₂.A' = ∅ ∧ τ₁.A' = σ.A' ∧ τ₁.lam = σ.lam ∧ τ₁.mu = σ.mu ∧
    τ₁.F = σ.F ∧ ∃ q ∈ P, τ₁.n = Function.update σ.n q (σ.n q + 1))

def hRep4 (a c : K) : ℕ := #((σ.A' ×ˢ C).filter fun p => p.1 * p.2 = a * c ∧ σ.lam.r a p.1 ∧ σ.mu.r c p.2)

def badLocus (R₀ : ℕ) : Finset K := σ.A'.filter fun a => #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.hRep4 C a p.2 < R₀)

def IsStuck (ε κ : ℝ) (R₀ : ℕ) : Prop := IsStandard P A C σ ∧
  (∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ localBallFamily P σ.n a = localBallFamily P σ.n a') ∧
  (#(σ.badLocus B C R₀) : ℝ) < κ / 2 * #σ.A' ∧ ∀ τ₁ τ₂ : SumProductState K, ¬ IsGoodSplit P A B C σ τ₁ τ₂ ε

end SumProductState

def LocalConcentration (K : Type) [Field K] [NumberField K] (κ K₁ : ℝ) (R₀ : ℕ) : Prop :=
  ∃ (T : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ),
    (∀ Γ ∈ T, Γ.Nonempty ∧ (0 : K) ∉ Γ) ∧ (∀ Γ, 0 ≤ wt Γ) ∧ ∑ Γ ∈ T, wt Γ = 1 ∧
    (∀ Γ ∈ T, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, valuationOrder2 q c = valuationOrder2 q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c') ∧
    (1 / 4 : ℝ) ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ ∧
    ∀ q ∈ S, 1 ≤ Δ q ∧
      ∑ Γ ∈ T, wt Γ * (∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q ∧
      κ ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2

end ArithmeticResults.SumProduct2
