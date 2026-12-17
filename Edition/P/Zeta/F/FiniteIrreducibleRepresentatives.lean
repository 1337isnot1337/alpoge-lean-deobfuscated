/- Reading edition
P.M04028 · Finite list of irreducible representations representing every irreducible

project-zeros · `ZetaTheory.ArtinHolomorphy3` (`w920300.w842245`, source line 9).
Combines `P.M94837` (`P.Zeta.D.DecompositionIntoIrreducibles`, source line 3), `P.M23038`
(`P.Zeta.I.IrreducibleEmbedsInRegular`, source line 4), and `P.M11892`
(`P.Zeta.I.IrreducibleMapsIntoProducts`, source line 5).

Single theorem: `exists_finite_irreducible_list` (`w622504`, source lines 17–37).
· Assumes only a finite group `{G : Type} [Group G] [Fintype G]` (15).
· Proves there exist `k : ℕ`, a family of finite-dimensional complex vector spaces
  `E : Fin k → Type` (with `AddCommGroup`, `Module ℂ` and `FiniteDimensional ℂ` instances), and
  representations `σ : ∀ j, Representation ℂ G (E j)` such that every `σ j` is irreducible and
  every finite-dimensional irreducible `ρ : Representation ℂ G V` (`V : Type`) satisfies
  `∃ j, Nonempty (ρ.Equiv (σ j))` (18–22).
· Note: the statement does not assert that the `σ j` are pairwise non-isomorphic or bound `k`; the
  list consists of all irreducible factors of the left regular representation, so duplicates may
  occur.

Proof outline:
1. Regular-representation decomposition (23–25): applies `exists_irreducible_decomposition2`
   (`w985761`, `P.M94837`) to `Representation.ofMulAction ℂ G G`, obtaining `k`, `E`, its three
   instance families `addInst` (`w674330`), `modInst` (`w399631`) and `finDimInst` (`w514551`),
   the irreducible family `σ`, and an equivalence `e` into `piRepresentation σ`.
2. Nonzero map into the regular representation (27): given irreducible `ρ`, applies
   `exists_nonzero_map_to_regular` (`w414597`, `P.M23038`) to get a nonzero intertwiner `f`.
3. Picking a factor (28–37): applies `exists_isomorphic_factor_of_ne_zero` (`w298805`, `P.M11892`)
   to `e.toIntertwiningMap.comp f`, which is nonzero because composing on the left with `e.symm`
   and rewriting by `Representation.Equiv.symm_apply_apply` turns `e.toIntertwiningMap.comp f = 0`
   into `f = 0` (29–37).
Note: the namespace name `ArtinHolomorphy3` is shared and left unchanged. No holomorphy
statement appears in this module.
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
  obtain ⟨k, E, addInst, modInst, finDimInst, σ, hσ, ⟨e⟩⟩ :=
    exists_irreducible_decomposition2 (G := G) (Representation.ofMulAction ℂ G G)
  refine ⟨k, E, addInst, modInst, finDimInst, σ, hσ, ?_⟩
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
