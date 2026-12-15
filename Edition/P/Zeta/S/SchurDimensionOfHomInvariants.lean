/- Reading edition
Transports intertwiners along an isomorphism and shows the space of invariant
homomorphisms between irreducible representations has dimension one if they are isomorphic
and zero otherwise.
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
