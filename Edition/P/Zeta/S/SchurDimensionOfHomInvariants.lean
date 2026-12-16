/- Reading edition
P.M08450 · What is the dimension of Hom_G(ρ, σ) between two irreducible representations?

This file belongs to project-zeros (namespace ZetaTheory.ArtinHolomorphy3, w920300.w842245) and
works under `variable {G : Type} [Group G] [Fintype G]` (original archive line 14), with vector
spaces `V, W : Type` carrying `[AddCommGroup]` and `[Module ℂ]`. Its main result
`finrank_hom_invariants_irreducible` (w658958, source lines 28–39, with `open Classical in` at
line 28 so the `if` condition is decidable) adds `[FiniteDimensional ℂ V]`,
`[FiniteDimensional ℂ W]`, `hρ : ρ.IsIrreducible`, and `hσ : σ.IsIrreducible`, and proves
  Module.finrank ℂ (ρ.linHom σ).invariants = if Nonempty (ρ.Equiv σ) then 1 else 0.

1. Transport in the codomain: `IntertwiningMap2.intertwiningEquivSelf` (v516805.w465443, source
   lines 16–26) takes `φ : ρ.Equiv σ` — without assuming `FiniteDimensional` on `V` or `W` — and
   builds `Representation.IntertwiningMap ρ σ ≃ₗ[ℂ] Representation.IntertwiningMap ρ ρ` by
   post-composing with `φ.symm.toIntertwiningMap` (line 19) and inverting via post-composition with
   `φ.toIntertwiningMap` (line 20). Linearity is checked at lines 21–22, and the two inverse laws
   at lines 23–26 by extensionality and `simp [IntertwiningMap.comp_apply]`.
2. Passing to intertwiners (line 33): `finrank_hom_invariants_irreducible` rewrites
   `Module.finrank ℂ (ρ.linHom σ).invariants` to `Module.finrank ℂ (IntertwiningMap ρ σ)` via
   `Representation.invariantsEquivIntertwiningMap`.
3. Isomorphic case (lines 34–37): given `⟨φ⟩ : Nonempty (ρ.Equiv σ)`, rewrites the rank to that of
   `IntertwiningMap ρ ρ` via `intertwiningEquivSelf φ` (line 36) and closes with Schur's lemma
   `Representation.IsIrreducible.finrank_intertwiningMap_self ρ` (line 37, using that `ℂ` is
   algebraically closed via `Mathlib.Analysis.Complex.Polynomial.Basic`, line 4).
4. Non-isomorphic case (lines 38–39): converts `¬ Nonempty (ρ.Equiv σ)` to `IsEmpty (ρ.Equiv σ)`
   (line 38) and closes with `Module.finrank_zero_of_subsingleton` (line 39).

Small-case check and boundaries: for `G = {±1}` with the trivial representation `ρ` and the sign
representation `σ` (`−1 ↦ −1`) on `ℂ`, the dimension is `1` for `(ρ, ρ)` and `0` for `(ρ, σ)`.
The irreducibility hypotheses exclude the `0`-dimensional representation (where `Hom_G(0, 0)` has
dimension `0`, not `1`), and `IsIrreducible.finrank_intertwiningMap_self` depends on working over
an algebraically closed field (and on finite-dimensionality).

Imported only by P.M09766 (AdditiveInvariantsAreHomDimensions), which applies
`finrank_hom_invariants_irreducible` to isolate the single matching irreducible summand.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

def IntertwiningMap2.intertwiningEquivSelf {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (φ : ρ.Equiv σ) :
    Representation.IntertwiningMap ρ σ ≃ₗ[ℂ] Representation.IntertwiningMap ρ ρ where
  toFun f := φ.symm.toIntertwiningMap.comp f
  invFun g := φ.toIntertwiningMap.comp g
  map_add' f g := Representation.IntertwiningMap.add_comp ..
  map_smul' a f := Representation.IntertwiningMap.comp_smul ..
  left_inv f := Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
    simp [Representation.IntertwiningMap.comp_apply]
  right_inv g := Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
    simp [Representation.IntertwiningMap.comp_apply]

open Classical in
theorem finrank_hom_invariants_irreducible {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) :
    Module.finrank ℂ (ρ.linHom σ).invariants = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  rw [(Representation.invariantsEquivIntertwiningMap ρ σ).finrank_eq]
  split_ifs with h
  · obtain ⟨φ⟩ := h
    rw [(IntertwiningMap2.intertwiningEquivSelf φ).finrank_eq]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · haveI : IsEmpty (ρ.Equiv σ) := not_nonempty_iff.mp h
    exact Module.finrank_zero_of_subsingleton

end

end ZetaTheory.ArtinHolomorphy3
