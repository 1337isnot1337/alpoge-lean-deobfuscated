/- Reading edition
Shows that the Hecke realization of any character of an abelian Galois group divides the
Dedekind zeta function of the top field, assuming realization and analytic continuation
hypotheses.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.T.TrivialCharacterRealizesDedekindZeta
import P.Analytic.N.NontrivialCharacterRealizationNonprincipal
import P.Analytic.D.DedekindZetaHeckeFactorization
import P.Analytic.E.EntireContinuationOfHeckeLSeries

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem realization_dividesDedekindZeta {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (hr : galoisCharacterRealization)
    (hhk : heckeAnalyticContinuation) (ψ : Gal(L/K) →* ℂˣ) : dividesDedekindZeta (Chebotarev.realizingHeckeCharacter hr ψ) L := by
  classical
  have hIdealMapOne : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (Chebotarev.realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).toFun I = 1 := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ x hx =>
      rw [Ideal.isUnit_iff.mp hx]
      exact (Chebotarev.realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).map_top
    | h₃ a p ha hp ih =>
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have hpp : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      rw [(Chebotarev.realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).map_mul, ih ha]
      rw [mul_one]
      exact Chebotarev.realizing_trivial_toFun_eq_one (K := K) (L := L) hr ⟨p, hpp, hp0⟩
  have hTrivialChar : (Chebotarev.realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).IsPrincipalCharacter :=
    fun I hI _ => hIdealMapOne I hI
  have hprinc : ∀ χ : Gal(L/K) →* ℂˣ, (Chebotarev.realizingHeckeCharacter hr χ).IsPrincipalCharacter ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      by_contra hNonzero
      exact Chebotarev.realizing_character_not_principal hr hab hNonzero h
    · rintro rfl
      exact hTrivialChar
  have hmem : ∀ χ : Gal(L/K) →* ℂˣ, χ ∈ Chebotarev.galoisCharacters K L := by
    intro χ
    simp [Chebotarev.galoisCharacters]
  choose F hDifferentiable3 hF using fun χ : Gal(L/K) →* ℂˣ => exists_entire_pole_removed_lSeries hhk (Chebotarev.realizingHeckeCharacter hr χ)
  refine ⟨F ψ, fun _ => 1, fun s => ∏ χ ∈ (Chebotarev.galoisCharacters K L).erase ψ, F χ s, hDifferentiable3 ψ,
    differentiable_const 1, ?_, hF ψ, fun _ _ => one_ne_zero, ?_⟩
  · exact Differentiable.fun_finsetProd (fun χ _ => hDifferentiable3 χ)
  · intro s hs
    rw [one_mul, Finset.mul_prod_erase (Chebotarev.galoisCharacters K L) (fun χ => F χ s) (hmem ψ),
      Finset.prod_congr rfl (fun χ _ => hF χ s hs), Finset.prod_mul_distrib,
      ← Chebotarev.dedekindZeta_eq_prod_heckeLSeries hr hab hs]
    congr 1
    rw [Finset.prod_congr rfl (fun χ _ => if_congr (hprinc χ) rfl rfl)]
    rw [Finset.prod_ite_eq' (Chebotarev.galoisCharacters K L) 1 (fun _ => s - 1)]
    simp [hmem 1]

end

end Deduction2.ZetaDivisibility
