/- Reading edition
Shows that two complex characters of an abelian Galois group agree whenever they agree on
Frobenius elements of all unramified maximal ideals not dividing a fixed nonzero ideal.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.F.FrobeniusGeneratorPowersViaDensity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem character_ext_of_frobenius_eq [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ χ' : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ RayNormReciprocity.isRamifiedPrime K L p →
      χ (RayNormReciprocity.arithmeticFrobeniusOrOne K L p) = χ' (RayNormReciprocity.arithmeticFrobeniusOrOne K L p)) : χ = χ' := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨q, hq, hcop, hqAux, u, hu, huAux⟩ := RayNormReciprocity.exists_unramified_prime_frobenius_power hab g ha
  have hna : ¬ a ≤ q := by
    intro hle
    have h1 : q ⊔ a = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
    rw [sup_eq_left.mpr hle] at h1
    exact hq.ne_top h1
  have key := h q hq hna hqAux
  rw [huAux] at key
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hu
  rw [← hm, map_pow χ, map_pow χ', key]

end

end Deduction2.ZetaDivisibility.CoverStatement
