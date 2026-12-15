/- Reading edition
Proves that each coordinate of a pair is algebraic over a transcendence basis drawn from
the coordinates, with a relation of bounded size.
-/

module
public import P.Arithmetic.P.PolynomialAndPresentationSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

theorem exists_alg_of_size_of_transcendence_basis (P : Pair) {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (b : Fin (P.M + 1)) :
    ∃ g, AlgOfSize2 g (P.x ∘ T) (P.x b) := by
  classical
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, ht⟩
    have := hT.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic (P.x b))
  have hNotIndep : ¬ AlgebraicIndependent ℤ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hNotIndep
  push Not at hNotIndep
  obtain ⟨H, hH, hHProp⟩ := hNotIndep
  obtain ⟨g, hg⟩ := exists_bounded3 H
  exact ⟨g, H, hHProp, hg, hH⟩

end ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
