/- Reading edition
Defines a sum of tensors selected by common tags on a subset and a tensor restricted by
matching coordinate colors to a distinguished tag.
-/

module

public import P.Auxiliary.W.WeightedTypeFunctionalCalculus

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V]

def subsetTaggedSum {M : Type} [Fintype M] [DecidableEq M] (S : Finset V) (m₀ : M) (T : M → (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀) then T m fun v => (z v).1 else 0

def copyColorToTag {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

end AuxiliaryTheory.PlanarValuation
