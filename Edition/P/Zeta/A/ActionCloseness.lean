/- Reading edition
Defines a closeness relation for two structural data under an action that is bijective in
its first argument at each second argument, with distance at most δ after the action is
applied coordinatewise to uniform samples. The relation is named `Le`; it is not an order.
Also adds a residue coordinatewise by casting its least residue value into another modulus.
-/

module

public import P.Zeta.G.GradedFamilyConstructions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

def Le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (ξ : StructuralData w Γ) (y : StructuralData w Δ) (δ : ℝ) :
    Prop :=
  (∀ d, Function.Bijective fun a => act a d) ∧
    ∀ (A : SampleDomain → Γ) (X : SampleDomain → Δ), Uniform2 (fun o => (A o, X o)) →
      dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) ≤ δ

def liftAdd {σ : Type} {Q q : σ → ℕ} (a : ∀ α, ZMod (Q α)) (d : ∀ α, ZMod (q α)) : ∀ α, ZMod (Q α) :=
  fun α => a α + ((d α).val : ZMod (Q α))

end ZetaTheory
