/- Reading edition
Proves that nested prime ideals of a complex polynomial ring with the same transcendence
degree of quotients must coincide, by contradiction using algebraic independence lifting.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private lemma eq_zero_of_factor_eq_zero_on_adjoin {ι : Type} {P Q : Ideal (MvPolynomial ι ℂ)} (hPQ : P ≤ Q)
    {n : ℕ} (w : Fin n → MvPolynomial ι ℂ ⧸ P)
    (hWitness : AlgebraicIndependent ℂ (Ideal.Quotient.factorₐ ℂ hPQ ∘ w))
    (s : Algebra.adjoin ℂ (Set.range w)) (hs : Ideal.Quotient.factorₐ ℂ hPQ (s : _) = 0) :
    s = 0 := by
  obtain ⟨f, hf⟩ : (s : MvPolynomial ι ℂ ⧸ P) ∈ (aeval (R := ℂ) w).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.2
  have hAevalZero : aeval (Ideal.Quotient.factorₐ ℂ hPQ ∘ w) f = 0 := by
    change aeval (fun i => Ideal.Quotient.factorₐ ℂ hPQ (w i)) f = 0
    rw [← MvPolynomial.comp_aeval_apply, ← hs, ← hf]
    rfl
  have : f = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hWitness
    exact hWitness (by rw [hAevalZero, map_zero])
  apply Subtype.ext
  rw [← hf, this, map_zero]
  rfl

theorem prime_eq_of_same_transcendence_degree : PrimeEqualityByDimension := by
  intro ι _ P Q n hP _ hPQ ⟨v, hWitness⟩ hP1
  by_contra hNonzero
  obtain ⟨q, hqQ, hqNotP⟩ : ∃ q ∈ Q, q ∉ P := SetLike.exists_of_lt (lt_of_le_of_ne hPQ hNonzero)
  choose a ha using fun j => Ideal.Quotient.mk_surjective (I := Q) (v j)
  set w : Fin n → MvPolynomial ι ℂ ⧸ P := fun j => Ideal.Quotient.mk P (a j)
  have hφw : Ideal.Quotient.factorₐ ℂ hPQ ∘ w = v := funext fun j => ha j
  have hw : AlgebraicIndependent ℂ w :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.factorₐ ℂ hPQ) (hφw ▸ hWitness)
  have halg : IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) (Ideal.Quotient.mk P q) := by
    by_contra hTraceEq12
    have hTransc := (hw.option_iff_transcendental _).mpr hTraceEq12
    exact hP1 _ (hTransc.comp (finSuccEquiv n) (finSuccEquiv n).injective)
  have hMkNeZero : Ideal.Quotient.mk P q ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : Ideal.Quotient.mk P q ∈ RingHom.ker (Ideal.Quotient.factorₐ ℂ hPQ) := by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hqQ
  apply Ideal.under_ne_bot_of_algebraic_mem hMkNeZero hmem halg
  rw [eq_bot_iff]
  intro s hs
  rw [Ideal.mem_bot]
  exact eq_zero_of_factor_eq_zero_on_adjoin hPQ w (hφw ▸ hWitness) s hs

end ArithmeticCore.AbelianHeights2
