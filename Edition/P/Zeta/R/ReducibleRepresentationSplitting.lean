/- Reading edition
P.M83032 · Splitting a reducible finite-dimensional complex representation

project-zeros · `ZetaTheory.ArtinHolomorphy3` (`w920300.w842245`, source line 11).
Imports `P.M64843` (`P.Zeta.A.ArtinEntireModelsAndRepInvariants`, line 3) together with Mathlib's
Maschke and semisimplicity modules (lines 4–5).

Single theorem: `exists_proper_decomposition_of_not_irreducible` (`w991132`, source lines 19–61).
· Assumes a finite group `{G : Type} [Group G] [Fintype G]` (17), a finite-dimensional nontrivial
  complex vector space `{V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Nontrivial V]`, a representation `ρ : Representation ℂ G V`, and `hρ : ¬ ρ.IsIrreducible`
  (19–20).
· Proves there exist finite-dimensional complex representations `ρ₁` on `V₁ : Type` and `ρ₂` on
  `V₂ : Type` satisfying `Module.finrank ℂ V₁ < Module.finrank ℂ V`,
  `Module.finrank ℂ V₂ < Module.finrank ℂ V`, and `Nonempty (ρ.Equiv (ρ₁.prod ρ₂))` (21–25).
  (The statement does not explicitly record `[Nontrivial V₁]` or `[Nontrivial V₂]`, only the two
  strict `finrank` inequalities.)
· Edge case: `[Nontrivial V]` is essential because a zero-dimensional space satisfies
  `¬ ρ.IsIrreducible` (since `⊥ = ⊤`) while having no representation of strictly smaller `finrank`
  in `ℕ`; `P.M94837` handles `[Subsingleton V]` separately.

Proof outline:
1. Invertible group order (27): `Nat.card_pos` on finite `G` gives `NeZero (Nat.card G : ℂ)`,
   activating Mathlib's Maschke `IsComplemented` instance on `Subrepresentation ρ`.
2. Proper nontrivial subrepresentation (28–38): `[Nontrivial V]` gives `(⊥ : Subrepresentation ρ)
   ≠ ⊤` (28–29), so `hρ` yields `p : Subrepresentation ρ` with `p ≠ ⊥` and `p ≠ ⊤` (`hPNeTop`,
   `w167635`, 30–38).
3. `G`-invariant complement (39–48): `exists_isCompl p` supplies `q` (39); `p ≠ ⊥` forces `q ≠ ⊤`
   (40–42); mapping `hpq.inf_eq_bot` and `hpq.sup_eq_top` through `Subrepresentation.toSubmodule`
   gives `IsCompl p.toSubmodule q.toSubmodule` (43–48).
4. Dimension drop and equivalence (49–61): both `p.toSubmodule` and `q.toSubmodule` are unequal to
   `⊤` (49–50), so `Submodule.finrank_lt` gives both strict inequalities (60).
   `Submodule.prodEquivOfIsCompl` (51) is proved `G`-equivariant on each summand by `ext x`
   (52–57), and `.symm` yields `ρ.Equiv (p.toRepresentation.prod q.toRepresentation)` (61).
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem exists_proper_decomposition_of_not_irreducible {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ G V)
    (hρ : ¬ ρ.IsIrreducible) :
    ∃ (V₁ V₂ : Type) (_ : AddCommGroup V₁) (_ : Module ℂ V₁) (_ : FiniteDimensional ℂ V₁)
      (_ : AddCommGroup V₂) (_ : Module ℂ V₂) (_ : FiniteDimensional ℂ V₂)
      (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂),
      Module.finrank ℂ V₁ < Module.finrank ℂ V ∧ Module.finrank ℂ V₂ < Module.finrank ℂ V ∧
        Nonempty (ρ.Equiv (ρ₁.prod ρ₂)) := by
  classical
  haveI : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := fun h =>
    bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)
  obtain ⟨p, hpb, hPNeTop⟩ : ∃ p : Subrepresentation ρ, p ≠ ⊥ ∧ p ≠ ⊤ := by
    by_contra h
    push_neg at h
    exact hρ
      { exists_pair_ne := ⟨⊥, ⊤, hbt⟩
        eq_bot_or_eq_top := fun a => by
          by_cases ha : a = ⊥
          · exact Or.inl ha
          · exact Or.inr (h a ha) }
  obtain ⟨q, hpq⟩ := exists_isCompl p
  have hqt : q ≠ ⊤ := by
    rintro rfl
    exact hpb (by simpa using hpq.inf_eq_bot)
  have hPQ : IsCompl p.toSubmodule q.toSubmodule := by
    constructor
    · rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hpq.inf_eq_bot
    · rw [codisjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hpq.sup_eq_top
  have hP : p.toSubmodule ≠ ⊤ := fun h => hPNeTop (show p = ⊤ from Subrepresentation.ext h)
  have hQ : q.toSubmodule ≠ ⊤ := fun h => hqt (show q = ⊤ from Subrepresentation.ext h)
  let e := Submodule.prodEquivOfIsCompl p.toSubmodule q.toSubmodule hPQ
  have he : ∀ g : G, e.toLinearMap ∘ₗ (p.toRepresentation.prod q.toRepresentation) g =
      ρ g ∘ₗ e.toLinearMap := by
    intro g
    ext x
    · simp [e, Submodule.coe_prodEquivOfIsCompl', Subrepresentation.toRepresentation]
    · simp [e, Submodule.coe_prodEquivOfIsCompl', Subrepresentation.toRepresentation]
  exact ⟨p.toSubmodule, q.toSubmodule, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, p.toRepresentation, q.toRepresentation,
    Submodule.finrank_lt hP, Submodule.finrank_lt hQ,
    ⟨(Representation.Equiv.mk e he).symm⟩⟩

end

end ZetaTheory.ArtinHolomorphy3
