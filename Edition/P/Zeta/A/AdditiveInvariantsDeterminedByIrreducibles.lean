/- Reading edition
P.M93005 · Why do values on irreducible representations determine every additive invariant?

Let `G : Type` be a finite group (`variable {G : Type} [Group G] [Fintype G]`, source line 14) in
project-zeros (namespace ZetaTheory.ArtinHolomorphy3, w920300.w842245). P.M64843 (line 3) defines
`RepInvariant G` (w432428) as a map sending each finite-dimensional complex representation `(V, ρ)`
with `V : Type` (universe `0`) to `ℕ`, and `isAdditiveRepInvariant N` (w588024) as the conjunction
of isomorphism invariance (`Nonempty (ρ.Equiv ρ') → N V ρ = N V' ρ'`) and binary direct-sum
additivity (`N (V × W) (ρ.prod σ) = N V ρ + N W σ`). Vanishing on zero spaces is not assumed in
`isAdditiveRepInvariant`; it is proved first.

1. Zero spaces vanish: `additiveInvariant_subsingleton_eq_zero` (w834988, source lines 16–24) takes
   `hN : isAdditiveRepInvariant N` and `[FiniteDimensional ℂ V]`, `[Subsingleton V]`, builds
   `e : ρ.Equiv (ρ.prod ρ)` from `LinearEquiv.ofSubsingleton V (V × V)` with equivariance closed by
   `Subsingleton.elim` (lines 19–21), and combines `hN.1` (`N V ρ = N (V × V) (ρ.prod ρ)`, line 22)
   with `hN.2` (`N (V × V) (ρ.prod ρ) = N V ρ + N V ρ`, line 23) to get `N V ρ = 0` by `omega`
   (line 24).
2. Uniqueness from irreducibles: `additiveInvariant_eq_of_irreducible_eq` (v585240, source lines
   26–45) assumes `h₁ : isAdditiveRepInvariant N₁`, `h₂ : isAdditiveRepInvariant N₂`, and `hirr`
   stating `N₁ V ρ = N₂ V ρ` for every finite-dimensional irreducible `(V, ρ)` (`V : Type`), and
   concludes `N₁ V ρ = N₂ V ρ` for all finite-dimensional `(V, ρ)`.
3. Strong induction on `n = Module.finrank ℂ V` (lines 30–35, `Nat.strong_induction_on`):
   - `Subsingleton V` (lines 37–38, covering `n = 0`): both sides equal `0` by `w834988`.
   - `Nontrivial V` and `ρ.IsIrreducible` (lines 39–40): immediate from `hirr V ρ hρ`.
   - `Nontrivial V` and `¬ ρ.IsIrreducible` (lines 41–45):
     `exists_proper_decomposition_of_not_irreducible` (w991132, P.M83032, line 4 — where
     `[Fintype G]` and Maschke's theorem over `ℂ` enter, using `[Nontrivial V]`) returns
     finite-dimensional `(V₁, ρ₁)` and `(V₂, ρ₂)` (`V₁, V₂ : Type`) with
     `finrank ℂ V₁ < finrank ℂ V`, `finrank ℂ V₂ < finrank ℂ V`, and `e : ρ.Equiv (ρ₁.prod ρ₂)`
     (line 41). Applying the induction hypothesis to both factors (lines 42–43) and rewriting by
     `h₁.1`, `h₂.1`, `h₁.2`, `h₂.2` closes the goal (lines 44–45).

Small-case check and boundaries: a `Subsingleton` space such as `PUnit` has `finrank = 0` and is
not irreducible, so `hirr` does not cover it; step 1 forces `N₁ = N₂ = 0`. For `G = 1` with `τ₁`
the trivial `1`-dimensional representation on `ℂ`, `N₁ V ρ = 2 * finrank ℂ V` and
`N₂ V ρ = 2 * finrank ℂ (ρ.linHom τ₁).invariants` are additive and both equal `2` on every
irreducible representation (each is isomorphic to `τ₁`), so they agree on all spaces (e.g. `6` on
`ℂ³`). Because `isAdditiveRepInvariant` only constrains direct sums `ρ.prod σ`, `[Fintype G]` and
characteristic `0` cannot be dropped (for `G = ℤ`, a nontrivial `2`-dimensional unipotent
representation does not split as a direct sum of irreducibles).

Imported only by P.M09766 (AdditiveInvariantsAreHomDimensions).
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.R.ReducibleRepresentationSplitting

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem additiveInvariant_subsingleton_eq_zero {N : RepInvariant G} (hN : isAdditiveRepInvariant N)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Subsingleton V]
    (ρ : Representation ℂ G V) : N V ρ = 0 := by
  have e : ρ.Equiv (ρ.prod ρ) :=
    Representation.Equiv.mk (LinearEquiv.ofSubsingleton V (V × V))
      (fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _)
  have h1 := hN.1 V (V × V) ρ (ρ.prod ρ) ⟨e⟩
  have h2 := hN.2 V V ρ ρ
  omega

theorem additiveInvariant_eq_of_irreducible_eq {N₁ N₂ : RepInvariant G} (h₁ : isAdditiveRepInvariant N₁) (h₂ : isAdditiveRepInvariant N₂)
    (hirr : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), ρ.IsIrreducible → N₁ V ρ = N₂ V ρ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : N₁ V ρ = N₂ V ρ := by
  suffices H : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n → N₁ V ρ = N₂ V ρ from
    H _ V ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [additiveInvariant_subsingleton_eq_zero h₁ ρ, additiveInvariant_subsingleton_eq_zero h₂ ρ]
  · by_cases hρ : ρ.IsIrreducible
    · exact hirr V ρ hρ
    · obtain ⟨V₁, V₂, i₁, m₁, f₁, i₂, m₂, f₂, ρ₁, ρ₂, hr₁, hr₂, ⟨e⟩⟩ := exists_proper_decomposition_of_not_irreducible ρ hρ
      have a := ih (Module.finrank ℂ V₁) (by omega) V₁ ρ₁ rfl
      have b := ih (Module.finrank ℂ V₂) (by omega) V₂ ρ₂ rfl
      rw [h₁.1 V (V₁ × V₂) ρ (ρ₁.prod ρ₂) ⟨e⟩, h₂.1 V (V₁ × V₂) ρ (ρ₁.prod ρ₂) ⟨e⟩,
        h₁.2 V₁ V₂ ρ₁ ρ₂, h₂.2 V₁ V₂ ρ₁ ρ₂, a, b]

end

end ZetaTheory.ArtinHolomorphy3
