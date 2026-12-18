/- Reading edition
Combines analytic and reciprocity hypotheses for an abelian Galois extension to construct
entire character factors with critical line zeros and a prescribed product condition.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.H.HeckeLSeriesEulerLogarithm
import P.Analytic.N.NumberFieldMangoldtBounds
import P.SpecialSubvarieties.D.DedekindZetaAnalyticConditions
import P.SpecialSubvarieties.C.CompletedDedekindZetaRiemannHypothesis
import P.Analytic.T.TrivialCharacterRealizesDedekindZeta
import P.Analytic.N.NontrivialCharacterRealizationNonprincipal
import P.SpecialSubvarieties.H.HeckeCompletedLogDerivative
import P.SpecialSubvarieties.N.NonprincipalHeckeEntireCompletion
import P.SpecialSubvarieties.S.ScaledDedekindAnalyticConditions
import P.SpecialSubvarieties.A.AbelianDedekindZetaFactorization

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
theorem exists_abelian_character_factors (hFE : dedekindZetaFunctionalEquation) (hERH2 : internalERH) (hhk : heckeAnalyticContinuation)
    (hOrderNonneg10 : completedHeckeGrowthBound) (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∃ (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ) (a b : (Gal(L/K) →* ℂˣ) → ℕ),
      (∀ ψ ∈ galoisCharacters K L, Core.satisfiesAnalyticConditions (F ψ) (realizingHeckeCharacter hr ψ).twistedMangoldt
        (if ψ = 1 then 1 else 0) (a ψ) (b ψ) (if ψ = 1 then |(discr L : ℝ)| else 1)) ∧
      (∀ ψ, a ψ + b ψ = Module.finrank ℚ K) ∧
      Core.hasReflectedNormSymmetry (fun s => ∏ ψ ∈ galoisCharacters K L, F ψ s) := by
  classical
  have hex : ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = (realizingHeckeCharacter hr ψ).heckeGammaFactor s * (realizingHeckeCharacter hr ψ).lSeries s :=
    fun ψ hψ => exists_entire_hecke_completion hhk hOrderNonneg10 _ (realizing_character_not_principal hr hab hψ)
  let scaledZeta : ℂ → ℂ := fun s =>
    ChebyshevBounds.dedekindZetaWitness hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2)
  let G : (Gal(L/K) →* ℂˣ) → ℂ → ℂ := fun ψ => if h : ψ = 1 then scaledZeta else (hex ψ h).choose
  have hGOne : G 1 = scaledZeta := by simp [G]
  have hGNeOne : ∀ ψ (h : ψ ≠ 1), G ψ = (hex ψ h).choose := fun ψ h => by simp [G, h]
  have hProdEq : ∀ s, ∏ ψ ∈ galoisCharacters K L, G ψ s = ChebyshevBounds.dedekindZetaWitness hFE L s :=
    prod_hecke_factors_eq_completed_dedekind hFE hr hab G hGOne (fun ψ h => by
      rw [hGNeOne ψ h]; exact ⟨(hex ψ h).choose_spec.1, (hex ψ h).choose_spec.2.2⟩)
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard : ∀ c : HeckeCharacter K, c.realSignPlaces.card ≤ nrRealPlaces K := fun c =>
    (Finset.card_le_univ _).trans_eq rfl
  refine ⟨G, fun ψ => if ψ = 1 then nrRealPlaces K + nrComplexPlaces K else
      nrRealPlaces K - (realizingHeckeCharacter hr ψ).realSignPlaces.card + nrComplexPlaces K,
    fun ψ => if ψ = 1 then nrComplexPlaces K else
      (realizingHeckeCharacter hr ψ).realSignPlaces.card + nrComplexPlaces K, ?_, ?_, ?_⟩
  · intro ψ hψ
    by_cases h : ψ = 1
    · subst h
      simp only [ite_true]
      rw [hGOne]
      have hc : (realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).twistedMangoldt =
          fun n => (ChebyshevBounds.numberFieldMangoldt K n : ℂ) := funext (realizing_trivial_twistedMangoldt_eq hr)
      rw [hc]
      exact scaled_dedekind_analytic_conditions hERH2 hFE hOrderNonneg10 K L
    · simp only [h, ite_false]
      rw [hGNeOne ψ h]
      obtain ⟨hd, hChoiceProp, heq⟩ := (hex ψ h).choose_spec
      refine ⟨hd, hChoiceProp, ?_, le_refl 1, ?_, ?_⟩
      · intro s hs
        have h0 : ChebyshevBounds.dedekindZetaWitness hFE L s = 0 := by
          rw [← hProdEq s]
          exact Finset.prod_eq_zero hψ (by rw [hGNeOne ψ h]; exact hs)
        exact ChebyshevBounds.completedZeta_zero_re_eq_half hERH2 hFE L h0
      · intro n
        have h1 := HeckeCharacter.norm_twistedMangoldt_le (realizingHeckeCharacter hr ψ) n
        have h2 := ChebyshevBounds.numberFieldMangoldt_le_degree_mul (K := K) n
        have hsum : nrRealPlaces K - (realizingHeckeCharacter hr ψ).realSignPlaces.card + nrComplexPlaces K +
            ((realizingHeckeCharacter hr ψ).realSignPlaces.card + nrComplexPlaces K) = Module.finrank ℚ K := by
          have := hcard (realizingHeckeCharacter hr ψ); omega
        rw [hsum]
        exact h1.trans h2
      · intro s hs
        have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have hLocalEq : (hex ψ h).choose =ᶠ[nhds s]
            fun z => (realizingHeckeCharacter hr ψ).heckeGammaFactor z * (realizingHeckeCharacter hr ψ).lSeries z :=
          Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => heq z hz)
        have hl : logDeriv (hex ψ h).choose s =
            logDeriv (fun z => (realizingHeckeCharacter hr ψ).heckeGammaFactor z * (realizingHeckeCharacter hr ψ).lSeries z) s := by
          simp only [logDeriv_apply, hLocalEq.deriv_eq, hLocalEq.eq_of_nhds]
        rw [hl]
        exact logDeriv_completed_hecke_eq (realizingHeckeCharacter hr ψ) hs
  · intro ψ
    by_cases h : ψ = 1
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]
      have := hcard (realizingHeckeCharacter hr ψ); omega
  · intro s
    simp only [hProdEq]
    exact ChebyshevBounds.dedekind_completed_reflected_symmetry hFE L s

end

end Chebotarev
end Deduction2
