/- Reading edition
Defines two perturbation properties bounding distances between images of scaled good
combined points by β/T for general profiles and rectangle representations.
-/

module
public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.P.ProfilePerturbationData
public import P.ZeroEstimates.Q.QuantitativeMainBoundComponents

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ProfilePerturbationBound2 (c : ℕ) (w : Setup2 L) {cp : PermutingSymmetry w.toExt} {p : Place2 L} (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) : Prop :=
  ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
      (N : ℕ) [NeZero N] (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers),
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      transfer16.UnitIntervalModel lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (transfer16.τ • u) = 0 → p.1.ι (transfer16.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : SampleDomain → 𝓞 L), Loc V₀ → Loc V₀' →
      prob (fun o => V₀ o ≠ w.galoisIntegerLift 1 transfer16.X o + u * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤ sc.τ / 4 →
      prob (fun o => V₀' o ≠ w.galoisIntegerLift 1 transfer16.X o + u' * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.IsGoodCombinedPoint sc transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (transfer16.U γ)) x →
      w.IsGoodCombinedPoint sc transfer16.a (fun α => α.elim V₀' fun γ => w.galoisIntegerLift 1 (transfer16.U γ)) x' →
      dist (S.nu2 (transfer16.betaScale2.toNNReal • x)) (S.nu2 (transfer16.betaScale2.toNNReal • x')) ≤ g.β / sc.T

def RectanglePerturbationBound (c : ℕ) (w : Setup2 L) {cp : PermutingSymmetry w.toExt} {p : Place2 L} (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) : Prop :=
  ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (TaggedSlotIndex : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → RectangleRepresentation g), (∀ α i, (TaggedSlotIndex α).φ i = 1) →
      (∀ α i, (TaggedSlotIndex α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (TaggedSlotIndex (none, τ)).f i = (TaggedSlotIndex (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (TaggedSlotIndex (none, τ)).f i = (TaggedSlotIndex (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (TaggedSlotIndex (none, τ')).f i = (TaggedSlotIndex (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
      (X : SampleDomain → ResidueVector w.D N) (T₀ : SampleDomain → bound12) (T₁ : SampleDomain → indexType2),
      (Fintype.card bound12 : ℝ) ≤ Real.exp sc.T → (Fintype.card indexType2 : ℝ) ≤ Real.exp sc.T →
      Uniform2 (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (U : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)),
      (∀ γ, Uniform2 (U γ)) → (∀ a, determinedBy (U (.inl a)) T₀) → (∀ b, determinedBy (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgNumbers γ ∧ (Fintype.card w.D : ℝ) * Real.log (AlgNumbers γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1 (U γ))) →
      (AlgNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : SampleDomain → 𝓞 L), Loc V₀ → Loc V₀' →
      prob (fun o => V₀ o ≠ w.galoisIntegerLift 1 X o + u * w.galoisIntegerLift 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      prob (fun o => V₀' o ≠ w.galoisIntegerLift 1 X o + u' * w.galoisIntegerLift 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.IsGoodCombinedPoint sc (fun i => (TaggedSlotIndex i).toBoundedStep) (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (U γ)) x →
      w.IsGoodCombinedPoint sc (fun i => (TaggedSlotIndex i).toBoundedStep) (fun α => α.elim V₀' fun γ => w.galoisIntegerLift 1 (U γ)) x' →
      dist (S.nu2 (g.β.toNNReal • x)) (S.nu2 (g.β.toNNReal • x')) ≤ g.β / sc.T

end ZetaTheory.SmallDigitFold
