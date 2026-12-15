/- Reading edition
Shows that a nonzero reducible finite-dimensional complex representation is isomorphic to
a direct sum of two representations of strictly smaller dimension.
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
