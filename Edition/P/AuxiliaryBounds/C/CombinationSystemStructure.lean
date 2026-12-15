/- Reading edition
Defines a combination system that additively and homogeneously combines families of level
maps with weights, plus constrained values along projective lines and a predicate fixing
their interpolated norms and distances.
-/

module

public import P.PrimeCoordinates.E.EquivariantProfileRealization
public import P.Analytic.N.NineModuleAggregateImport
public import P.AuxiliaryBounds.W.WeightedSupportSystemLinearity

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (IsGenerated supportFiberLimit)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory Polynomial

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone

section WeightedLevelCombination

variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p)

def FixedByStabilizerInCone {Γ : Type} (Z : SampleDomain → Γ) (y : W.M.F) : Prop := IsGenerated W y ∧ Invariant2 Z y

structure WeightedLevelCombination (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → SampleDomain → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) →
    W.M.F
  weightedGeneratorSum_add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a b,
    Uniform2 (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  tScale : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (t : ℝ≥0)
    a, Uniform2 (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a b,
    Uniform2 (fun ω α => E α ω) →
    pairing2 (comb E a) (comb E b) =
      ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logWindowWidth η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → SampleDomain → ZMod (p ^ n))
    (i : τ ↪ σ) a, Uniform2 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  hEquivariant : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (g : RenamingGroup),
    Uniform2 (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  familyChange : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → SampleDomain → ZMod (p ^ n)) a,
    Uniform2 (fun ω α => E α ω) → Uniform2 (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 →
      ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  shearMatrix : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → Uniform2 (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω)
      a = comb E a
  indepComp : ∀ {Δ : Type} (E : SampleDomain → ZMod (p ^ n)) (Z : SampleDomain → Δ) (κ : Δ → ZMod (p ^ n)) a
    (ϱ : ℝ≥0), Uniform2 E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • partitionValue W Z =
      comb (fun _ : Unit => E) a ⊞₂ ϱ • partitionValue W Z
  mass : ∀ (E : SampleDomain → ZMod (p ^ n)) a, Uniform2 E →
    pairing2 (comb (fun _ : Unit => E) a) (partitionValue W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * logWindowWidth η
  independent_combination : ∀ {Δ : Type} (E : SampleDomain → ZMod (p ^ n)) (Z : SampleDomain → Δ) a, Uniform2 E → Indep E Z →
    pairing2 (comb (fun _ : Unit => E) a) (partitionValue W fun ω => (E ω, Z ω)) =
      ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * logWindowWidth η
  multProd : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a,
    Uniform2 (fun ω α => E α ω) → IsGenerated W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (Z : SampleDomain → Δ)
    a b (y y' : W.M.F), Uniform2 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z →
    FixedByStabilizerInCone W Z y → FixedByStabilizerInCone W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : SampleDomain → ZMod (p ^ n)) (Z : SampleDomain → Δ) a (y : W.M.F), Uniform2 E → Loc Z →
    FixedByStabilizerInCone W Z y → 0 ≤ pairing2 (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (k : ℕ),
    Uniform2 (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).extendedGroupLaw ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).extendedGroupLaw ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm2 (comb E a) ^ (2 * k)
  pointChange : ∀ (E E' : SampleDomain → ZMod (p ^ n)) a (ϱ : ℝ≥0), Uniform2 E → Uniform2 E' →
    (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤
      4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a,
    Uniform2 (fun ω α => E α ω) → (comb E a).mean2 = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a
    (β : σ → (ZMod (p ^ n))ˣ), Uniform2 (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}

open Classical in
def WeightedLevelCombination.shiftedCombination {n η Λ} (𝒥 : WeightedLevelCombination W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : SampleDomain → ZMod (p ^ n))
    (s : OnePoint (ZMod p)) : W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0

open Classical in
def WeightedLevelCombination.HasFibreInterpIdentities {n η Λ} (𝒥 : WeightedLevelCombination W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (ZMod p)), Uniform2 (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := supportFiberLimit p (N.map (embed2 p))
      (fun v => (lo η l).toNNReal • 𝒥.shiftedCombination l j E₁ E₂ (Function.invFun (embed2 p) v)) (embed2 p s)
    norm2 h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * logWindowWidth η -
            2 * N.card * lo η l * (hi2 η l - lo η l) + (hi2 η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.shiftedCombination l j E₁ E₂ s) ^ 2 =
      hi2 η l ^ 2 - lo η l ^ 2

end WeightedLevelCombination

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
