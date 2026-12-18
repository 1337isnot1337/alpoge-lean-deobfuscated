/- Reading edition
Identifies the trivial character’s L-series with the Dedekind zeta function and bounds
general character coefficients by the number of ideals of each norm.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

private lemma coeff_eq_sum_absNorm_fiber (c : HeckeCharacter K) (n : ℕ) :
    c.coeff n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I := by
  unfold HeckeCharacter.coeff
  exact finsum_mem_eq_finite_toFinset_sum _ _

private lemma card_absNorm_fiber_eq_finset_card (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
  Nat.card_eq_card_finite_toFinset _

theorem one_coeff_eq_card_absNorm_fiber (n : ℕ) :
    (trivialValue K).coeff n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [coeff_eq_sum_absNorm_fiber, card_absNorm_fiber_eq_finset_card]
  simp [HeckeCharacter.trivialValue]

theorem one_lSeries_eq_dedekindZeta (s : ℂ) : (trivialValue K).lSeries s = dedekindZeta K s := by
  simp only [HeckeCharacter.lSeries, dedekindZeta]
  congr 1
  funext n
  exact one_coeff_eq_card_absNorm_fiber n

theorem one_gammaFactor (s : ℂ) :
    (trivialValue K).heckeGammaFactor s = Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  simp [HeckeCharacter.heckeGammaFactor, HeckeCharacter.trivialValue]

theorem one_isPrincipal : (trivialValue K).IsPrincipalCharacter := fun _ _ _ => rfl

theorem norm_coeff_le_card_absNorm_fiber (c : HeckeCharacter K) (n : ℕ) :
    ‖c.coeff n‖ ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [coeff_eq_sum_absNorm_fiber, card_absNorm_fiber_eq_finset_card]
  calc ‖∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I‖
      ≤ ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, ‖c.toFun I‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun I _ => c.norm_le_one I
    _ = _ := by simp

theorem coeff_one2 (c : HeckeCharacter K) : c.coeff 1 = 1 := by
  have hs : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} :=
    Set.ext fun _ => Ideal.absNorm_eq_one_iff
  show ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = 1}, c.toFun I = 1
  rw [hs, finsum_mem_singleton, c.map_top]

end HeckeCharacter

end Deduction2
