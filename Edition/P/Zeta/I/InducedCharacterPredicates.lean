/- Reading edition
Defines integer combinations of characters induced from linear characters of subgroups,
groups with, for some prime p, a normal cyclic subgroup whose order is coprime to p
and whose index is a power of p, and irreducibility of complex representations.
-/

module

public import P.Zeta.I.InducedCharacterStatements

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


def isIntCombInducedLinear {G : Type*} [Group G] [Fintype G] (f : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
    ∀ g : G, f g = ∑ i, (n i : ℂ) * inducedCharacter (H i) (ψ i) g

def isQuasiElementary (H : Type*) [Group H] : Prop :=
  ∃ (p : ℕ) (C : Subgroup H), p.Prime ∧ IsCyclic C ∧ C.Normal ∧ (Nat.card C).Coprime p ∧
    ∃ k : ℕ, C.index = p ^ k

def isIrreducibleRep {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ H W) : Prop :=
  Nontrivial W ∧ ∀ U : Submodule ℂ W, (∀ h : H, ∀ u ∈ U, τ h u ∈ U) → U = ⊥ ∨ U = ⊤

end ZetaTheory
