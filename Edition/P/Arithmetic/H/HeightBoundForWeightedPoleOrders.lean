/- Reading edition
Bounds the sum of pole orders weighted by logarithmic ideal norms by the logarithmic
height using the finite place contribution.
-/

module
public import P.Arithmetic.V.ValuationHeightAndWeightedAbcReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain Real

private lemma vanishingOrder_zero {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    projectiveVanishingOrder v (0 : F) = 0 := by
  simp [projectiveVanishingOrder]

private lemma finite_place_poslog_sum_le_height {F : Type} [Field F] [NumberField F] (x : F) :
    (∑ᶠ w : FinitePlace F, log⁺ (w x)) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (posLog_nonneg)
  linarith

theorem pole_order_sum_le_height (h : FinitePlacePosLogFormula) : PoleSumHeightBound := by
  intro F _ _ x
  by_cases hx : x = 0
  · subst hx
    simp only [vanishingOrder_zero, Int.cast_zero, neg_zero, max_self, zero_mul, finsum_zero]
    exact Height.zero_le_logHeight₁ _
  · calc (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(projectiveVanishingOrder v x : ℝ)) * logNorm2 v)
        = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
            log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x) :=
          finsum_congr fun v ↦ (h F v x hx).symm
      _ = ∑ᶠ w : FinitePlace F, log⁺ (w x) :=
          finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log⁺ (w x))
      _ ≤ Height.logHeight₁ x := finite_place_poslog_sum_le_height x

end ArithmeticCore.ProjectiveVanishingOrders
