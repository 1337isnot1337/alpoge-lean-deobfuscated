/- Reading edition
States the propositional ingredients of an entropy-based sum-product argument over number
fields and bundles them in a structure, from which the core concentration statement, its
impossibility and the final sum-product bounds are assembled.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions
public import P.Consequences.A.ArithmeticToTorusMomentEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset Real NumberField IsDedekindDomain Module ArithmeticCore.V.Vojta Height
open scoped Pointwise Classical

def EntropyBasics : Prop := ∀ {Ω α β γ : Type} (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), μ.IsProbability →
  0 ≤ μ.condEntropy X Y ∧ μ.condEntropy X Y ≤ μ.partitionEntropy X ∧ μ.partitionEntropy X ≤ Real.log #(μ.supp.image X) ∧
  (μ.IsDeterminedBy Z Y → μ.condEntropy X Z ≤ μ.condEntropy X Y) ∧ (μ.IsDeterminedBy Y X → μ.condEntropy X Y = 0) ∧
  μ.condEntropy (fun ω => (X ω, Z ω)) Y = μ.condEntropy Z Y + μ.condEntropy X (fun ω => (Y ω, Z ω))

def CopyEntropyBound (ε κ : ℝ) : Prop := ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂)
  (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsProbability → μ₂.IsProbability →
  (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.abelianProd μ₂).copyFiltration W).hProb2 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.abelianProd μ₂).condEntropy (fun ω => x ω.1) W ≤ ε * (μ₁.condEntropy x al + μ₂.condEntropy y be)

def CopyBoundExists : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ CopyEntropyBound ε κ

def SmallEntropyCopyBound : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : FiniteDistribution Ω₁)
  (μ₂ : FiniteDistribution Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsProbability → μ₂.IsProbability →
  (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  μ₁.condEntropy x al + μ₂.condEntropy y be < Real.exp (-21 / ε) →
  (μ₁.abelianProd μ₂).condEntropy (fun ω => x ω.1) W ≤ ε * (μ₁.condEntropy x al + μ₂.condEntropy y be)

def CopyCollisionBound : Prop := ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : FiniteDistribution Ω₁)
  (μ₂ : FiniteDistribution Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsProbability → μ₂.IsProbability →
  (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.abelianProd μ₂).copyFiltration W).hProb2 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.abelianProd μ₂).condEntropy (fun ω => x ω.1) W ≤
    κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * (μ₁.condEntropy x al + μ₂.condEntropy y be)

def IntegerSpreadDichotomy : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.IsProbability → μ₂.IsProbability →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.hProb2 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.hProb2 fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.hProb2 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.hProb2 fun ω => mu ω = l) →
  (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.abelianProd μ₂).hProb2 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.abelianProd μ₂).copyFiltration W).hProb2 (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.expect2 (fun ω => |(X ω : ℝ)|) + μ₂.expect2 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def ConditionalGuessing : Prop := ∀ {Ω α β : Type} (μ : FiniteDistribution Ω) (T : Ω → α) (V : Ω → β) (E : Ω → Prop) (K γ : ℝ), μ.IsProbability →
  0 < γ → μ.condEntropy T V ≤ K → γ ≤ μ.hProb2 E →
    ∃ τ : β → α, γ / 2 * Real.exp (-2 * K / γ) ≤ μ.hProb2 fun ω => E ω ∧ T ω = τ (V ω)

def SmallEntropyFromBasics : Prop := EntropyBasics → SmallEntropyCopyBound
def CollisionBoundFromBasics : Prop := EntropyBasics → CopyCollisionBound
def CopyBoundFromParts : Prop := SmallEntropyCopyBound → CopyCollisionBound → CopyBoundExists
def SpreadFromBasics : Prop := EntropyBasics → IntegerSpreadDichotomy
def GuessingFromBasics : Prop := EntropyBasics → ConditionalGuessing

def stableScales (X : Finset ℂ) (ν : ℂ → ℝ) (θ : ℝ) (x : ℂ) : Set ℤ :=
  {l | ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤ (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y}

def ArchimedeanScaleBound : Prop := ∀ (θ : ℝ) (N : ℕ) (X₁ X₂ : Finset ℂ) (ν₁ ν₂ : ℂ → ℝ), 0 < θ → θ < 1 / 4 → 1 ≤ N →
  (∀ y ∈ X₁, 1 / (N : ℝ) ≤ ν₁ y) → (∀ y ∈ X₂, 1 / (N : ℝ) ^ 2 ≤ ν₂ y) → ∑ y ∈ X₁, ν₁ y ≤ 1 → ∑ y ∈ X₂, ν₂ y ≤ 1 →
  (∀ x ∈ X₁, ((stableScales X₁ ν₁ θ x).ncard : ℝ) ≤ 5 * Real.log N / θ) ∧
  (∀ x ∈ X₂, ((stableScales X₂ ν₂ θ x).ncard : ℝ) ≤ 10 * Real.log N / θ) ∧
  ∀ σ c : ℂ, c ≠ 0 → (#((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    ⌊Real.logb 2 ‖c‖⌋ ∉ Set.image2 (· - ·) (stableScales X₂ ν₂ θ (a * c)) (stableScales X₁ ν₁ θ (σ - a))) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ)))

def ArchimedeanEntropyBound : Prop := ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  C₀ * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).condEntropy (fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def ArchimedeanFromScales : Prop := EntropyBasics → ArchimedeanScaleBound → ArchimedeanEntropyBound

namespace SumProductState
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

def initialState3 (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (baseSetoid : Setoid K) : SumProductState K := ⟨A, n₀, ⊤, baseSetoid, Setoid.comap Prod.snd baseSetoid⟩

def IsSeparated2 (σ : SumProductState K) : Prop := ∀ a ∈ σ.A', ∀ a' ∈ σ.A', localBallFamily P σ.n a = localBallFamily P σ.n a' → a = a'

def HasFewRepresentations (σ : SumProductState K) (R₀ : ℕ) : Prop :=
  #σ.A' * #B * #C ≤ 2 * #((σ.A' ×ˢ B ×ˢ C).filter fun ω => σ.hRep4 C ω.1 ω.2.2 < R₀)

end SumProductState

def DecompositionLemma : Prop := EntropyBasics → ∀ (ε κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ₀ : SumProductState K), 0 < ε → 0 < κ → κ ≤ 1 / 2 →
  B.Nonempty → C.Nonempty → P.Nonempty → σ₀.IsStandard P A C →
  ∃ L : Finset (SumProductState K), (∀ τ ∈ L, τ.IsStandard P A C ∧ σ₀.n ≤ τ.n ∧ τ.lam ≤ σ₀.lam ∧ τ.mu ≤ σ₀.mu ∧ τ.F ≤ σ₀.F ∧
      (τ.IsStuck P A B C ε κ R₀ ∨ τ.IsSeparated2 P ∨ τ.HasFewRepresentations B C R₀)) ∧
    (L : Set (SumProductState K)).PairwiseDisjoint SumProductState.A' ∧ L.biUnion SumProductState.A' = σ₀.A' ∧
    σ₀.transferCost P B C - ε * σ₀.distancePotential P B C - 4 * Real.log 2 / κ ≤ ∑ τ ∈ L, (#τ.A' / #σ₀.A' : ℝ) * τ.transferCost P B C

def TransferCostCountingContradiction : Prop := EntropyBasics → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (n₀ : HeightOneSpectrum (𝓞 K) → ℤ)
  (baseSetoid : Setoid K) (L : Finset (SumProductState K)),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).condEntropy (fun ω => Quotient.mk baseSetoid ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  (∀ a ∈ A, ∀ a' ∈ A, localBallFamily P n₀ a = localBallFamily P n₀ a') →
  (∀ τ ∈ L, τ.IsStandard P A C ∧ τ.mu ≤ baseSetoid ∧ (τ.IsSeparated2 P ∨ τ.HasFewRepresentations B C R₀)) →
  (L : Set (SumProductState K)).PairwiseDisjoint SumProductState.A' → L.biUnion SumProductState.A' = A →
  (SumProductState.initialState3 A n₀ baseSetoid).transferCost P B C - η / 70 * (SumProductState.initialState3 A n₀ baseSetoid).distancePotential P B C - 4 * Real.log 2 / κ ≤
    ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.transferCost P B C → False

def ExistsStuckState : Prop := EntropyBasics → DecompositionLemma → TransferCostCountingContradiction → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (baseSetoid : Setoid K),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → P.Nonempty → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationOrder2 q x = 0) →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).condEntropy (fun ω => Quotient.mk baseSetoid ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  ∃ σ : SumProductState K, σ.mu ≤ baseSetoid ∧ σ.IsStuck P A B C (η / 70) κ R₀

namespace SumProductState
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : SumProductState K)

def badPrimes2 : Finset (HeightOneSpectrum (𝓞 K)) := P.filter fun q =>
  ¬ (∀ a ∈ σ.A', ∀ a' ∈ σ.A', σ.lam.r a a' → valuationOrder2 q a = valuationOrder2 q a') ∨ ¬ (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → valuationOrder2 q c = valuationOrder2 q c')

def hIncl (ω : K × K × K) : K × Quotient σ.lam × Quotient σ.mu :=
  (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)

def HasValuationSpread (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (m : K → ℤ) (K₁ κ₁ : ℝ) : Prop := 1 ≤ Δ ∧
  (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → m c = m c') ∧
  (σ.extendedGroupLaw B C).expect2 (fun ω => |(valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2|) ≤ K₁ * Δ ∧
  κ₁ ≤ ((σ.extendedGroupLaw B C).copyFiltration σ.hIncl).hProb2 fun p => (Δ : ℤ) ≤ |valuationOrder2 q p.1.2.2 - valuationOrder2 q p.2.2.2|

def nearPairMass (q : HeightOneSpectrum (𝓞 K)) (Δ R₀ : ℕ) : ℝ :=
  ((σ.extendedGroupLaw B C).copyFiltration σ.hIncl).hProb2 fun p => R₀ ≤ σ.hRep4 C p.1.1 p.1.2.2 ∧
    (p.1.2.2 = p.2.2.2 ∨ (Δ : ℤ) ≤ 3 * valuationOrder2 q (p.2.2.2 / p.1.2.2 - 1))

end SumProductState

def SpreadAtBadPrimes : Prop := EntropyBasics → IntegerSpreadDichotomy → ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : SumProductState K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationOrder2 q x = 0) → σ.IsStuck P A B C ε κ R₀ →
    ∀ q ∈ σ.badPrimes2 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.HasValuationSpread B C q Δ m K₁ κ₁

def NearPairMassBound : Prop := EntropyBasics → ConditionalGuessing → ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 0 < κ₁ →
  0 < K₁ → CopyEntropyBound ε κ → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : SumProductState K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationOrder2 q x = 0) → σ.IsStuck P A B C ε κ R₀ →
    ∀ q ∈ σ.badPrimes2 P C, ∀ (Δ : ℕ) (m : K → ℤ), σ.HasValuationSpread B C q Δ m K₁ κ₁ → κ₃ ≤ σ.nearPairMass B C q Δ R₀

def ConcentrationOfStuck : Prop := ∀ (ε κ κ₁ K₁ κ₃ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : SumProductState K), 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ →
  B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationOrder2 q x = 0) → σ.mu ≤ archimedeanDyadicSetoid K →
  σ.IsStuck P A B C ε κ R₀ →
  (∀ q ∈ σ.badPrimes2 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.HasValuationSpread B C q Δ m K₁ κ₁ ∧ κ₃ ≤ σ.nearPairMass B C q Δ R₀) →
  LocalConcentration K κ₃ K₁ R₀

def StuckImpliesConcentration : Prop := ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  CopyEntropyBound ε κ → ∃ κ₃ K₁ : ℝ, 0 < κ₃ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : SumProductState K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuationOrder2 q x = 0) → σ.mu ≤ archimedeanDyadicSetoid K →
    σ.IsStuck P A B C ε κ R₀ → LocalConcentration K κ₃ K₁ R₀

def StuckAssembly : Prop := EntropyBasics → IntegerSpreadDichotomy → ConditionalGuessing → SpreadAtBadPrimes → NearPairMassBound → ConcentrationOfStuck → StuckImpliesConcentration

def Core : Prop := ∀ η : ℝ, 0 < η → ∃ κ K₁ : ℝ, 0 < κ ∧ 0 < K₁ ∧ ∀ r R₀ : ℕ, ∃ N₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) → LocalConcentration K κ K₁ R₀

def CoreAssembly : Prop := EntropyBasics → CopyBoundExists → IntegerSpreadDichotomy → ConditionalGuessing → ArchimedeanEntropyBound → ExistsStuckState → DecompositionLemma → TransferCostCountingContradiction → StuckImpliesConcentration →
  Core

def HeightOfRatioBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (c c' : K),
  c ≠ 0 → c' ≠ 0 → (∀ q ∉ S, valuationOrder2 q c = valuationOrder2 q c') → (∀ w : InfinitePlace K, w c' < 2 * w c) →
    affineHeight2 (c' / c) ≤ Real.log 2 + (∑ q ∈ S, |(valuationOrder2 q c' : ℝ) - valuationOrder2 q c| * logNorm2 q) / finrank ℚ K

def NorthcottFinite : Prop := ∀ (r : ℕ) (H : ℝ), ∃ M : ℕ, ∀ (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeight2 x ≤ H) → #U ≤ M

def ExceptionalTupleDensity : Prop := ∀ e m : ℕ, ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) →
    (#((Fintype.piFinset U).filter fun u => Exceptional2 e u) : ℝ) * R ≤ D * #(Fintype.piFinset U)

def UnitEquationBound (G : ℕ → ℕ) : Prop := ∀ g k : ℕ, 3 * k + 2 ≤ g → ∀ (K : Type) [Field K] [NumberField K],
  finrank ℚ K ≤ g → ∀ (s : K) (t : Fin k → K), s ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1) →
    ¬ Exceptional2 (G g) (fun o : Option (Fin k) => o.elim s t) →
    ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, valuationOrder2 p s = 0 ∧ ∀ j, valuationOrder2 p (t j) = 0) →
      ∑ p ∈ Q, ∑ j, (max 0 (valuationOrder2 p (t j - 1)) : ℝ) * logNorm2 p ≤ ∑ p ∈ Q, logNorm2 p +
        (logHeight₁ s + ∑ j, (logHeight₁ (t j) + 2 * logHeight₁ (t j - 1))) / (g + 1) +
        Real.log |(discr K : ℝ)| + G g

def UnitBoundFromFrame : Prop := PolynomialBoundProperties → ∀ G, ArithmeticResults.TorusEigenfunctions.ExceptionalOrLocalPairBound G → UnitEquationBound G

def DiscriminantHeightBound2 : Prop := ∀ r : ℕ, ∃ a b : ℝ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeight2 (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (a * T + b)

def HeightAndValuationDescent : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K' →+* K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ x : K', affineHeight2 (φ x) = affineHeight2 x) ∧
  ∃ Q : Finset (HeightOneSpectrum (𝓞 K')), (∑ p ∈ Q, logNorm2 p) / finrank ℚ K' ≤ ∑ q ∈ S, logNorm2 q ∧
    (∀ x : K', (∑ q ∈ S, (max 0 (valuationOrder2 q (φ x)) : ℝ) * logNorm2 q) / finrank ℚ K ≤
      (∑ p ∈ Q, (max 0 (valuationOrder2 p x) : ℝ) * logNorm2 p) / finrank ℚ K') ∧
    ∀ x : K', x ≠ 0 → (∀ q ∉ S, valuationOrder2 q (φ x) = 0) → ∀ p ∉ Q, valuationOrder2 p x = 0

def DescendToGeneratedField : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K),
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (φ : K' →+* K) (u' : Fin k → K'),
    (∀ j, φ (u' j) = u j) ∧ IntermediateField.adjoin ℚ (Set.range u') = ⊤

def UniformUnitEquationBound : Prop := ∀ r : ℕ, ∃ a : ℝ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (e : ℕ) (C₁ : ℝ),
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, valuationOrder2 q s = 0 ∧ ∀ j, valuationOrder2 q (u j) = 0) → affineHeight2 s ≤ T → (∀ j, affineHeight2 (u j) ≤ T) →
    ¬ Exceptional2 e (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (valuationOrder2 q (u j - 1)) : ℝ) * logNorm2 q) / finrank ℚ K ≤
        ∑ q ∈ S, logNorm2 q + a * T + ε * ∑ j, affineHeight2 (u j) + C₁

def UniformBoundFromParts : Prop := PolynomialBoundProperties → DiscriminantHeightBound2 → HeightAndValuationDescent → DescendToGeneratedField → ∀ G : ℕ → ℕ, UnitEquationBound G → UniformUnitEquationBound

def NoConcentration : Prop := ∀ (r : ℕ) (κ K₁ : ℝ), 0 < κ → 0 < K₁ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ¬ LocalConcentration K κ K₁ R₀

def NoConcentrationFromParts : Prop := HeightOfRatioBound → NorthcottFinite → ExceptionalTupleDensity → UniformUnitEquationBound → NoConcentration

def SumProductImpliesManyFold : Prop := SumProduct2 → IteratedSumProduct

structure CoreInputs : Prop where
  finite_entropy_laws : EntropyBasics
  small_entropy_summand_recovery : SmallEntropyFromBasics
  cond_entropy_bound_of_sq_sum : CollisionBoundFromBasics
  hInput22 : CopyBoundFromParts
  hSpread2 : SpreadFromBasics
  event_bound_of_cond_entropy : GuessingFromBasics
  complex_dyadic_counting_bound : ArchimedeanScaleBound
  archimedean_from_scales : ArchimedeanFromScales
  sum_product_state_decomposition : DecompositionLemma
  count : TransferCostCountingContradiction
  exists_stable_state_of_small_growth : ExistsStuckState
  hSpreadBad : SpreadAtBadPrimes
  hNearPairMass : NearPairMassBound
  local_concentration_of_stuck : ConcentrationOfStuck
  hStuckAssembly : StuckAssembly
  core_assembly : CoreAssembly
  log_height_div_le_of_valuation_eq : HeightOfRatioBound
  polynomial_companion_statement : NorthcottFinite
  exceptional_tuple_density : ExceptionalTupleDensity
  group_estimate_of_polynomial_bound : UnitBoundFromFrame
  reducedDiscriminantSize : DiscriminantHeightBound2
  descend : HeightAndValuationDescent
  exists_generating_tuple_embedding : DescendToGeneratedField
  hUniformBound20 : UniformBoundFromParts
  one_var_elimination_bound : NoConcentrationFromParts
  hSumProduct : SumProductImpliesManyFold

theorem CoreInputs.core4 (s : CoreInputs) : Core :=
  s.core_assembly s.finite_entropy_laws (s.hInput22 (s.small_entropy_summand_recovery s.finite_entropy_laws) (s.cond_entropy_bound_of_sq_sum s.finite_entropy_laws))
    (s.hSpread2 s.finite_entropy_laws) (s.event_bound_of_cond_entropy s.finite_entropy_laws) (s.archimedean_from_scales s.finite_entropy_laws s.complex_dyadic_counting_bound) s.exists_stable_state_of_small_growth
    s.sum_product_state_decomposition s.count
    (s.hStuckAssembly s.finite_entropy_laws (s.hSpread2 s.finite_entropy_laws) (s.event_bound_of_cond_entropy s.finite_entropy_laws) s.hSpreadBad s.hNearPairMass s.local_concentration_of_stuck)

theorem CoreInputs.no_concentration_of_ingredients (s : CoreInputs) (sizes : PolynomialBoundProperties) {G : ℕ → ℕ} (frame : ArithmeticResults.TorusEigenfunctions.ExceptionalOrLocalPairBound G) :
    NoConcentration :=
  s.one_var_elimination_bound s.log_height_div_le_of_valuation_eq s.polynomial_companion_statement s.exceptional_tuple_density
    (s.hUniformBound20 sizes s.reducedDiscriminantSize s.descend s.exists_generating_tuple_embedding G (s.group_estimate_of_polynomial_bound sizes G frame))

theorem CoreInputs.effective_height_results (s : CoreInputs) (sizes : PolynomialBoundProperties) {G : ℕ → ℕ} (frame : ArithmeticResults.TorusEigenfunctions.ExceptionalOrLocalPairBound G) :
    SumProduct2 ∧ IteratedSumProduct := by
  have sp : SumProduct2 := by
    intro d η hη
    obtain ⟨κ, K₁, hκ, hK₁, core⟩ := s.core4 η hη
    obtain ⟨R₀, -, hR₀⟩ := s.no_concentration_of_ingredients sizes frame d κ K₁ hκ hK₁
    obtain ⟨N₀, hN₀⟩ := core d R₀
    refine ⟨N₀, fun F _ _ hF A B C N hA hB hC hU0Lt hZero7 hAN hBN hScaled hN => ?_⟩
    by_contra h
    push_neg at h
    exact hR₀ F hF (hN₀ F hF A B C N hA hB hC hU0Lt hZero7 hAN hBN hScaled hN h.1 h.2)
  exact ⟨sp, s.hSumProduct sp⟩

end ArithmeticResults.SumProduct2
