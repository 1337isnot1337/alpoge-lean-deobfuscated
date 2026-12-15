/- Reading edition
Identifies each graded piece with the span of degree-n monomials in the coordinates and
bounds its rank by the number of variables raised to the n-th power.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.T.ThetaConeScaledDerivationConstruction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.AbelianHeights2 Fintype
open scoped Nat

variable {g M : ℕ}

private lemma gradedPiece_eq_span_monomials {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (n : ℕ) :
    gradedPiece B y n = Submodule.span B (Set.range (indexedProduct y : (Fin n → ι) → K)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction n with
    | zero =>
      rw [gradedPiece, pow_zero, Submodule.one_eq_span]
      refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨Fin.elim0, by simp [indexedProduct]⟩
    | succ n ih =>
      rw [gradedPiece, pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      have ha' : a ∈ Submodule.span B (Set.range (indexedProduct y : (Fin n → ι) → K)) := ih ha
      have hmul : Submodule.span B (Set.range (indexedProduct y : (Fin n → ι) → K)) *
          Submodule.span B (Set.range y) ≤
          Submodule.span B (Set.range (indexedProduct y : (Fin (n + 1) → ι) → K)) := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨Fin.snoc β i, ?_⟩
        simp [indexedProduct, Fin.prod_univ_castSucc]
      exact hmul (Submodule.mul_mem_mul ha' hb)
  · rintro _ ⟨β, rfl⟩
    exact monomialProduct_mem_gradedPiece B y β

theorem finrank_gradedPiece_le {B K ι : Type} [CommRing B] [Nontrivial B] [Field K] [Algebra B K] [Fintype ι]
    (y : ι → K) (n : ℕ) : Module.finrank B (gradedPiece B y n) ≤ Fintype.card ι ^ n := by
  rw [gradedPiece_eq_span_monomials]
  have h := finrank_range_le_card (R := B) (indexedProduct y : (Fin n → ι) → K)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
