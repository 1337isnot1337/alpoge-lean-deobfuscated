/- Reading edition
Uses Noetherianity to select finitely many homogeneous integer polynomials satisfying the
vanishing condition that generate the ideal spanned by all such polynomials.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial

private theorem exists_finset_subset_span_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set R) :=
  (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian _)

private theorem enumerate_homogeneous_finset {σ : Type*} {P : MvPolynomial σ ℤ → Prop}
    (T : Finset (MvPolynomial σ ℤ)) (hT : ∀ G ∈ T, ∃ e, G.IsHomogeneous e ∧ P G) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial σ ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, P (g j)) ∧ Set.range g = (T : Set _) := by
  refine ⟨T.card, fun j => (T.equivFin.symm j : MvPolynomial σ ℤ),
    fun j => Classical.choose (hT _ (T.equivFin.symm j).2),
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).1,
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).2, ?_⟩
  ext G
  constructor
  · rintro ⟨j, rfl⟩
    exact (T.equivFin.symm j).2
  · intro hG
    exact ⟨T.equivFin ⟨G, hG⟩, by simp⟩

theorem vanishing_ideal_fin_gen : VanishingIdealFinGen := by
  intro k _ _ V D θ
  obtain ⟨T, hTS, hSpan⟩ := exists_finset_subset_span_eq
    {G : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ |
      ∃ e, G.IsHomogeneous e ∧ V.VanishesOnSupport θ D G}
  obtain ⟨r, g, deg, hhom, hEvalZero, hrange⟩ :=
    enumerate_homogeneous_finset (P := V.VanishesOnSupport θ D) T fun G hG => hTS hG
  refine ⟨r, g, deg, hhom, hEvalZero, fun G e hG hWitness => ?_⟩
  rw [hrange, ← hSpan]
  exact Ideal.subset_span ⟨e, hG, hWitness⟩

end ArithmeticCore.V.SchemeSetting2
