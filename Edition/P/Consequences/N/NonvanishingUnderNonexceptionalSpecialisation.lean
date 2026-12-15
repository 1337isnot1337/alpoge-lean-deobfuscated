/- Reading edition
Shows that a bounded integer polynomial nonvanishing on size-controlled field elements
remains nonvanishing after specialisation, provided the specialised base coordinates avoid
an exceptional set.
-/

module
public import P.Vojta.P.PolynomialCoefficientNormEstimates
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds

@[expose] public section

namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open MvPolynomial ArithmeticCore.V.Vojta

theorem aeval_ne_zero_of_not_exceptional {G : ℕ → ℕ} (hGrowth9 : Good G) (hAlgEstimate : Size2.SpecialisationVanishingBound G) (E : IndependentParameterField)
    {ι κ : Type} (W : ι → E.K) (tauIndex : E.τ → ι) (hτ : W ∘ tauIndex = E.y) (a : κ → E.K) (m : ℕ)
    (hW : ∀ l, AlgOfSize2 (Vojta.tripleGrowthOfTower G m) E.y (W l))
    (ha : ∀ j, AlgOfSize2 (Vojta.tripleGrowthOfTower G m) E.y (a j))
    (A : MvPolynomial κ ℤ) (hA : Bounded2 (Vojta.tripleGrowthOfTower G m) A) (hEvalNe52 : aeval a A ≠ 0)
    {F : Type} [Field F] (x : ι → F) (b : κ → F) (hspec : Specialises2 (Sum.elim W a) (Sum.elim x b))
    (hBelowFind : ¬ Exceptional2 (G (Vojta.boxParameterBound G m)) (x ∘ tauIndex)) : aeval b A ≠ 0 := by
  intro hb
  have hτ' : Sum.elim W a ∘ (Sum.inl ∘ tauIndex) = E.y := hτ
  have hAllL : ∀ l, AlgOfSize2 (Vojta.tripleGrowthOfTower G m) E.y (Sum.elim W a l) := by
    rintro (l | j)
    exacts [hW l, ha j]
  have hAevalNe : aeval (Sum.elim W a) (rename Sum.inr A) ≠ 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  obtain ⟨H, hHNonneg, hHDeg, hHEval⟩ := hAlgEstimate E (Vojta.tripleGrowthOfTower G m) (ι ⊕ κ) (Sum.elim W a) (Sum.inl ∘ tauIndex)
    (rename Sum.inr A) hτ' hAllL (Bounded2.rename Sum.inr hA) hAevalNe
  have hAevalZero : aeval (Sum.elim x b) (rename Sum.inr A) = 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  have hle : Vojta.tripleGrowthOfTower G m ≤ Vojta.boxParameterBound G m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hGMono : G (Vojta.tripleGrowthOfTower G m) ≤ G (Vojta.boxParameterBound G m) := hGrowth9.1 hle
  exact hBelowFind ⟨H, hHNonneg, hHDeg.mono hGMono, hHEval F (Sum.elim x b) hspec hAevalZero⟩

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
