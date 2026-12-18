/- Reading edition
Assuming the functional equation and character realization hypotheses for abelian
extensions, shows the product of completed Hecke factors over all Galois characters equals
the completed Dedekind zeta of L.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.T.TrivialCharacterRealizesDedekindZeta
import P.Analytic.I.InfinityTypeOfRealizingHeckeCharacter
import P.Analytic.D.DedekindZetaHeckeFactorization
import P.SpecialSubvarieties.H.HeckeGammaFactorProduct

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem prod_hecke_factors_eq_completed_dedekind (hFE : dedekindZetaFunctionalEquation) (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ)
    (hFOne2 : F 1 = fun s =>
      ChebyshevBounds.dedekindZetaWitness hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
    (hF : ∀ ψ, ψ ≠ 1 → Differentiable ℂ (F ψ) ∧
      ∀ s : ℂ, 1 < s.re → F ψ s = (realizingHeckeCharacter hr ψ).heckeGammaFactor s * (realizingHeckeCharacter hr ψ).lSeries s)
    (s : ℂ) : ∏ ψ ∈ galoisCharacters K L, F ψ s = ChebyshevBounds.dedekindZetaWitness hFE L s := by
  classical
  have hK0 : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have hDiscrNe : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero L)
  have hFactor : ∀ z : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
      (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (z / 2) =
      ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) := by
    intro z
    rw [← Complex.mul_cpow_ofReal_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)), ← Complex.ofReal_mul, mul_div_cancel₀ _ hK0]
  have key : ∀ z : ℂ, 1 < z.re → ∏ ψ ∈ galoisCharacters K L, F ψ z = ChebyshevBounds.dedekindZetaWitness hFE L z := by
    intro z hz
    have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ galoisCharacters K L := by simp [galoisCharacters]
    have hProdErase : ∏ ψ ∈ (galoisCharacters K L).erase 1, F ψ z = ∏ ψ ∈ (galoisCharacters K L).erase 1,
        (realizingHeckeCharacter hr ψ).heckeGammaFactor z * (realizingHeckeCharacter hr ψ).lSeries z :=
      Finset.prod_congr rfl (fun ψ hψ => (hF ψ (Finset.ne_of_mem_erase hψ)).2 z hz)
    have hFOne : F 1 z = z * (z - 1) * ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
        ((realizingHeckeCharacter (K := K) (L := L) hr 1).heckeGammaFactor z *
          (realizingHeckeCharacter (K := K) (L := L) hr 1).lSeries z) := by
      rw [hFOne2]
      simp only
      rw [ChebyshevBounds.completedZeta_eq_of_one_lt_re hFE K hz, realizing_trivial_lSeries_eq_dedekindZeta hr hz, HeckeCharacter.heckeGammaFactor,
        supportSet_trivial_character_empty hr, ← hFactor z]
      simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
      ring
    rw [← Finset.mul_prod_erase _ _ h1, hProdErase, hFOne, mul_assoc,
      Finset.mul_prod_erase _ (fun ψ => (realizingHeckeCharacter hr ψ).heckeGammaFactor z * (realizingHeckeCharacter hr ψ).lSeries z) h1,
      Finset.prod_mul_distrib, prod_gammaFactor_eq_dedekind_gamma hr hab z, ← dedekindZeta_eq_prod_heckeLSeries hr hab hz,
      ChebyshevBounds.completedZeta_eq_of_one_lt_re hFE L hz]
    ring
  have hdiff : ∀ ψ, Differentiable ℂ (F ψ) := by
    intro ψ
    by_cases h : ψ = 1
    · subst h
      rw [hFOne2]
      refine (ChebyshevBounds.differentiable_completedZeta hFE K).mul (fun z => ?_)
      refine DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero hDiscrNe hK0)
    · exact (hF ψ h).1
  have hProdDiff : Differentiable ℂ (fun z => ∏ ψ ∈ galoisCharacters K L, F ψ z) :=
    Differentiable.fun_finsetProd (fun ψ _ => hdiff ψ)
  have hFuncEq := ChebyshevBounds.differentiable_completedZeta hFE L
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have heq : (fun z => ∏ ψ ∈ galoisCharacters K L, F ψ z) =ᶠ[nhds (2 : ℂ)] ChebyshevBounds.dedekindZetaWitness hFE L :=
    Filter.eventually_of_mem (hopen.mem_nhds h2) (fun z hz => key z hz)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ => hProdDiff.analyticAt z) (fun z _ => hFuncEq.analyticAt z) isPreconnected_univ
    (Set.mem_univ 2) heq (Set.mem_univ s)

end

end Chebotarev
end Deduction2
