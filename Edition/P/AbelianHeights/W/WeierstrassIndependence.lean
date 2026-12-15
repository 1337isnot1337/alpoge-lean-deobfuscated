/- Reading edition
Proves the Weierstrass coordinate independence statement from derivative matching of forms
and chart point extension, writing products of chart units as images of monomials.
-/

module

public import P.AbelianHeights.R.ReductionStepStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {B T : Type} [CommRing B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem prod_chartUnit_eq_tmul (β : Fin F.order → F.Source2) :
    ∏ i, (chartUnit F B T (β i) : T ⊗[B] ratioAlgebra B F.coord) =
      (1 : T) ⊗ₜ[B] gradedPieceToTorus B F.coord F.origin F.order
        ⟨indexedProduct F.coord β, monomialProduct_mem_gradedPiece _ _ _⟩ := by
  have h : gradedPieceToTorus B F.coord F.origin F.order
      ⟨indexedProduct F.coord β, monomialProduct_mem_gradedPiece _ _ _⟩ =
        ∏ i, (coordRatioUnit B F.genericCoord_ne_zero F.origin (β i) : ratioAlgebra B F.coord) := by
    apply Subtype.ext
    simp [gradedPieceToTorus, coordRatioUnit, indexedProduct, Finset.prod_div_distrib]
  rw [h, ← Algebra.TensorProduct.includeRight_apply, map_prod]
  rfl

theorem weierstrassIndependenceReduction_holds : weierstrassIndependenceReduction := by
  intro hCorrelation hScale R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hGood hDerivAux hTransfer A _ x hBadCard
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := π.exists_point A (x.comp (algebraMap B T))
    obtain ⟨e', hESpec⟩ :=
      hScale B K F.Source2 T A F.coord F.genericCoord_ne_zero F.origin x e hGood.2.1 he
    have hOrigin : 𝒟.chart2 𝒟.origin = chartRing2 T (chartUnit F B T) F.origin := by
      rw [hDerivAux.2.2.2.1, hDerivAux.2.2.2.2.2.1]
    refine ⟨e'.comp (Subalgebra.equivOfEq _ _ hOrigin : _ →+* _), fun w => ?_⟩
    simpa using hESpec w
  · obtain ⟨β, hβ⟩ := π.independent A (x.comp (algebraMap B T)) hBadCard
    refine ⟨β, ?_⟩
    convert hβ using 1
    funext b ⟨E, j, l⟩
    exact congrArg x (hCorrelation R K g F B T π 𝒟 μ hDerivAux hTransfer _ _
      ((hTransfer.1 (β b)).trans (prod_chartUnit_eq_tmul (β b))) E j l)

end ArithmeticCore.AbelianHeights2.LogChartPatching
