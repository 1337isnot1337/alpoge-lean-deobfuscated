/- Reading edition
Proves there is a finite list of irreducible representations such that every irreducible
finite-dimensional representation is isomorphic to one of them.
-/

module

public import P.Zeta.D.DecompositionIntoIrreducibles
public import P.Zeta.I.IrreducibleEmbedsInRegular
public import P.Zeta.I.IrreducibleMapsIntoProducts

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem exists_finite_irreducible_list :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible → ∃ j, Nonempty (ρ.Equiv (σ j)) := by
  obtain ⟨k, E, hOneLeITwo, hAlphaBound, hPowBound, σ, hσ, ⟨e⟩⟩ :=
    exists_irreducible_decomposition2 (G := G) (Representation.ofMulAction ℂ G G)
  refine ⟨k, E, hOneLeITwo, hAlphaBound, hPowBound, σ, hσ, ?_⟩
  intro V _ _ _ ρ hρ
  obtain ⟨f, hf⟩ := exists_nonzero_map_to_regular ρ hρ
  refine exists_isomorphic_factor_of_ne_zero ρ σ hρ hσ (e.toIntertwiningMap.comp f) ?_
  intro h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h1 := congrArg
    (fun φ : Representation.IntertwiningMap ρ (piRepresentation σ) => e.symm (φ v)) h
  simpa [Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.symm_apply_apply] using h1

end

end ZetaTheory.ArtinHolomorphy3
