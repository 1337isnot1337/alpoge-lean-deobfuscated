/- Reading edition
P.M09766 · Why does every additive invariant equal dim Hom_G(−, τ) for some τ?

Let `G : Type` be a finite group (`variable {G : Type} [Group G] [Fintype G]`, source line 18) in
project-zeros (namespace ZetaTheory.ArtinHolomorphy3, w920300.w842245). With `RepInvariant G`
(w432428), `isAdditiveRepInvariant` (w588024), and `piRepresentation` (w121098) from P.M64843
(line 3), this file assembles P.M04028, P.M89108, P.M27406, P.M08450, and P.M93005 (lines 4–8).
First, `isAdditive_finrank_hom` (w066031, source lines 20–29) shows that for any finite-dimensional
`(W, τ)` (`W : Type`), `fun V ρ => Module.finrank ℂ (ρ.linHom τ).invariants` satisfies
`isAdditiveRepInvariant`, unpacking `Nonempty (ρ.Equiv ρ')` to apply
`finrank_hom_invariants_of_equiv` (w024137, P.M89108, lines 25–27) and using
`finrank_hom_prod_invariants` (w885496, P.M89108, lines 28–29).

Conversely, `exists_representing_rep` (w159497, source lines 31–77, with `open Classical in` at
line 31) shows that for every `N : RepInvariant G` with `hN : isAdditiveRepInvariant N`, there
exists a finite-dimensional complex representation `(W, τ)` (`W : Type`) such that
  N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants
for every finite-dimensional `(V, ρ)` (`V : Type`). Because `N` is `ℕ`-valued, multiplicities are
automatically nonnegative; uniqueness of `(W, τ)` up to isomorphism is not asserted here.

1. Finite covering list and deduplication (lines 37–39). `exists_finite_irreducible_list`
   (w622504, P.M04028, using `[Fintype G]`) yields `k : ℕ` and finite-dimensional irreducibles
   `(E j, σ j)` (`j : Fin k`, `E j : Type`) such that every finite-dimensional irreducible is
   isomorphic to some `σ j` (`hcov`). P.M04028 states no pairwise non-isomorphism condition
   (it decomposes the regular representation, where a `d`-dimensional irreducible occurs `d` times),
   so lines 38–39 define `a : Fin k → ℕ` keeping only the first representative of each class:
   `a j = 0` if `∃ i < j, Nonempty ((σ i).Equiv (σ j))`, and `a j = N (E j) (σ j)` otherwise.
2. Building `(W, τ)` (lines 40–41). Set `W := ∀ j, Fin (a j) → E j` and
   `τ := piRepresentation fun j => piRepresentation fun _ : Fin (a j) => σ j`. Finite-dimensionality
   of `W` is inferred from `Fin k`, `Fin (a j)`, and each `E j` (when `a j = 0`, `Fin 0 → E j` is
   `0`-dimensional).
3. Reducing to irreducibles (lines 43–46). `additiveInvariant_eq_of_irreducible_eq` (v585240,
   P.M93005) applied to `hN` and `isAdditive_finrank_hom τ` reduces to an arbitrary
   finite-dimensional irreducible `(U, π)` (line 44). Applying `finrank_hom_pi_invariants` (w944115,
   P.M27406) twice expands the right-hand side to
     ∑ j : Fin k, a j * Module.finrank ℂ (π.linHom (σ j)).invariants   (line 46).
4. Isolating the least matching index (lines 47–77). Let
   `S := {j : Fin k | Nonempty (π.Equiv (σ j))}` (line 48); `hcov` gives `j₁ ∈ S` (lines 47, 49),
   so `j₀ := S.min'` exists with `f₀ : π.Equiv (σ j₀)` and `j₀ ≤ j` for every `j` with `π ≃ σ j`
   (lines 50–54). Minimality yields
   `a j₀ = N (E j₀) (σ j₀)` (lines 55–58, since `i < j₀` with `σ i ≃ σ j₀` implies `π ≃ σ i` via
   `f₀.trans e.symm`, contradicting `j₀ ≤ i`) and `a j = 0` for every `j ≠ j₀` with `π ≃ σ j`
   (lines 59–63, since `j₀ < j` and `σ j₀ ≃ σ j` via `f₀.symm.trans f`). Rewriting each summand by
   `finrank_hom_invariants_irreducible` (w658958, P.M08450, line 67) gives
   `a j₀ * 1 = N (E j₀) (σ j₀)` for `j = j₀` (lines 68–70), and for `j ≠ j₀` (line 71) either `0`
   via `ha` and `zero_mul` when `π ≃ σ j` (lines 72–73) or `a j * 0 = 0` otherwise (line 74).
   Collapsing the sum leaves `N (E j₀) (σ j₀)` (lines 75–76), which equals `N U π` by `hN.1` and
   `f₀` (line 77).

Small-case check: for `G = 1` with a duplicated list `k = 2`, `σ 0 = σ 1 = trivial ℂ`, and
`N V ρ = 3 * finrank ℂ V`, we get `a 0 = 3`, `a 1 = 0`, `W ≃ ℂ³ × {0}`, and the sum for
`π = trivial ℂ` is `3 * 1 + 0 * 1 = 3` (without deduplication it would be `6`). For `N = 0`
identically, `a j = 0` for all `j` and `W` is `0`-dimensional, giving `0` on every `(V, ρ)`.

Imported only by P.M94670 (HolomorphyFromArtinStatement), which applies `exists_representing_rep`
to the additive invariant sending each finite-dimensional complex representation `ρ` of
`L ≃ₐ[K] L` to the vanishing order `(analyticOrderAt f_ρ s₀).toNat` of its chosen entire Artin
model `f_ρ` at `s₀`.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.F.FiniteIrreducibleRepresentatives
public import P.Zeta.H.HomInvariantsOfDirectSums
public import P.Zeta.H.HomIntoProductRepresentation
public import P.Zeta.S.SchurDimensionOfHomInvariants
public import P.Zeta.A.AdditiveInvariantsDeterminedByIrreducibles

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem isAdditive_finrank_hom {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G W) :
    isAdditiveRepInvariant (G := G) (fun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) => Module.finrank ℂ (ρ.linHom τ).invariants) := by
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h
    obtain ⟨e⟩ := h
    exact finrank_hom_invariants_of_equiv ρ ρ' τ e
  · intro V V' _ _ _ _ _ _ ρ σ
    exact finrank_hom_prod_invariants ρ σ τ

open Classical in
theorem exists_representing_rep {N : RepInvariant G} (hN : isAdditiveRepInvariant N) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants := by
  obtain ⟨k, E, _, _, _, σ, hirr, hcov⟩ := exists_finite_irreducible_list (G := G)
  obtain ⟨a, hADef⟩ : ∃ a : Fin k → ℕ, ∀ j, a j =
      if ∃ i < j, Nonempty ((σ i).Equiv (σ j)) then 0 else N (E j) (σ j) := ⟨_, fun _ => rfl⟩
  refine ⟨∀ j, Fin (a j) → E j, inferInstance, inferInstance, inferInstance,
    piRepresentation fun j => piRepresentation fun _ : Fin (a j) => σ j, ?_⟩
  intro V _ _ _ ρ
  refine additiveInvariant_eq_of_irreducible_eq hN (isAdditive_finrank_hom _) ?_ ρ
  intro U _ _ _ π hπ
  show N U π = Module.finrank ℂ (π.linHom (piRepresentation fun j => piRepresentation fun _ : Fin (a j) => σ j)).invariants
  simp only [finrank_hom_pi_invariants, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨j₁, hj₁⟩ := hcov U π hπ
  set S : Finset (Fin k) := Finset.univ.filter fun j => Nonempty (π.Equiv (σ j)) with hS
  have hSNonempty : S.Nonempty := ⟨j₁, by simp [S, hj₁]⟩
  obtain ⟨j₀, hMinIndexMem, hMinIndexLe⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
    ⟨S.min' hSNonempty, S.min'_mem hSNonempty, fun j hj => S.min'_le j hj⟩
  have hEquivAtMin : Nonempty (π.Equiv (σ j₀)) := by simpa [S] using hMinIndexMem
  have hMinLeOfEquiv : ∀ j, Nonempty (π.Equiv (σ j)) → j₀ ≤ j := fun j hj => hMinIndexLe j (by simp [S, hj])
  obtain ⟨f₀⟩ := hEquivAtMin
  have ha₀ : a j₀ = N (E j₀) (σ j₀) := by
    rw [hADef, if_neg]
    rintro ⟨i, hi, ⟨e⟩⟩
    exact absurd (hMinLeOfEquiv i ⟨f₀.trans e.symm⟩) (not_le.mpr hi)
  have ha : ∀ j, j ≠ j₀ → Nonempty (π.Equiv (σ j)) → a j = 0 := by
    intro j hJNeMin hn
    obtain ⟨f⟩ := hn
    have hlt : j₀ < j := lt_of_le_of_ne (hMinLeOfEquiv j ⟨f⟩) (Ne.symm hJNeMin)
    rw [hADef, if_pos ⟨j₀, hlt, ⟨f₀.symm.trans f⟩⟩]
  have key : ∀ j, a j * Module.finrank ℂ (π.linHom (σ j)).invariants =
      if j = j₀ then N (E j₀) (σ j₀) else 0 := by
    intro j
    rw [finrank_hom_invariants_irreducible π (σ j) hπ (hirr j)]
    by_cases hJEqBase : j = j₀
    · subst hJEqBase
      rw [if_pos ⟨f₀⟩, if_pos rfl, ha₀, mul_one]
    · rw [if_neg hJEqBase]
      by_cases hn : Nonempty (π.Equiv (σ j))
      · rw [ha j hJEqBase hn, zero_mul]
      · rw [if_neg hn, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hN.1 U (E j₀) π (σ j₀) ⟨f₀⟩

end

end ZetaTheory.ArtinHolomorphy3
