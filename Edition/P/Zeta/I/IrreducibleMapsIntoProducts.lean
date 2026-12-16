/- Reading edition
P.M11892 · Nonzero intertwiner from an irreducible into a product hits an isomorphic factor

project-zeros · `ZetaTheory.ArtinHolomorphy3` (`w920300.w842245`, source line 7).
Imports `P.M64843` (`P.Zeta.A.ArtinEntireModelsAndRepInvariants`, source line 3).

Single theorem: `exists_isomorphic_factor_of_ne_zero` (`w298805`, source lines 15–40).
· Assumes `{G : Type} [Group G] [Fintype G]` (13), finite-dimensional complex representations `ρ`
  on `V : Type` and `σ i` on `E i : Type` indexed by `{ι : Type} [Fintype ι]`, irreducibility
  hypotheses `hρ : ρ.IsIrreducible` and `hσ : ∀ i, (σ i).IsIrreducible`, and a nonzero intertwiner
  `f : Representation.IntertwiningMap ρ (piRepresentation σ)` with `hf : f ≠ 0` (15–18).
  (`[Fintype G]`, `[Fintype ι]` and `[FiniteDimensional ℂ ...]` are declared in the signature; the
  proof itself uses only coordinate projection and Schur's lemma.)
· Proves `∃ i, Nonempty (ρ.Equiv (σ i))` (19). Uniqueness of `i` is not asserted; when `ι` is
  empty, `hf : f ≠ 0` is contradictory.

Proof outline:
1. Nonzero component (21–29): since `f ≠ 0`, extensionality (`IntertwiningMap.ext`, `LinearMap.ext`,
   `funext`) yields an index `i : ι` with `LinearMap.proj i ∘ₗ f.toLinearMap ≠ 0`.
2. Factor intertwiner (30–35): packages `LinearMap.proj i ∘ₗ f.toLinearMap` as
   `componentMap : Representation.IntertwiningMap ρ (σ i)` (`w379032`), verifying equivariance by
   evaluating `f.isIntertwining' g` at `i`.
3. Schur's lemma (36–40): `Representation.IsIrreducible.bijective_or_eq_zero componentMap` splits
   into bijectivity, yielding `componentMap.ofBijective hb : ρ.Equiv (σ i)` (39), and
   `componentMap = 0`, contradicting `LinearMap.proj i ∘ₗ f.toLinearMap ≠ 0` (40).

Called by `P.M04028`.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem exists_isomorphic_factor_of_ne_zero {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (ρ : Representation ℂ G V) (σ : ∀ i, Representation ℂ G (E i)) (hρ : ρ.IsIrreducible)
    (hσ : ∀ i, (σ i).IsIrreducible) (f : Representation.IntertwiningMap ρ (piRepresentation σ)) (hf : f ≠ 0) :
    ∃ i, Nonempty (ρ.Equiv (σ i)) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, LinearMap.proj i ∘ₗ f.toLinearMap ≠ 0 := by
    by_contra h
    push_neg at h
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    funext i
    exact LinearMap.congr_fun (h i) v
  let componentMap : Representation.IntertwiningMap ρ (σ i) :=
    (LinearMap.proj i ∘ₗ f.toLinearMap).intertwiningMap_of_isIntertwiningMap ρ (σ i) (by
      intro g v
      have hg := LinearMap.congr_fun (f.isIntertwining' g) v
      change f.toLinearMap (ρ g v) i = σ i g (f.toLinearMap v i)
      exact congrFun hg i)
  haveI := hρ
  haveI := hσ i
  rcases Representation.IsIrreducible.bijective_or_eq_zero componentMap with hb | h0
  · exact ⟨i, ⟨componentMap.ofBijective hb⟩⟩
  · exact absurd (congrArg Representation.IntertwiningMap.toLinearMap h0) hi

end

end ZetaTheory.ArtinHolomorphy3
