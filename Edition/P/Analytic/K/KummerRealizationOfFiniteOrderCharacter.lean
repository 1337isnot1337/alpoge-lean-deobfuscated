/- Reading edition
Shows that a Hecke character of exponent n over a field containing primitive n-th roots of
unity agrees, away from a nonzero ideal, with a Galois character evaluated at Frobenius in
an abelian extension.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.K.KummerRealizationAvoidingPrimes

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_kummer_realization {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : HeckeCharacter K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ RayNormReciprocity.isRamifiedPrime K L p ∧ c.toFun p = ψ (RayNormReciprocity.arithmeticFrobeniusOrOne K L p) := by
  obtain ⟨L, hOneLeITwo, hAlphaLe, hOneLeSecond, hScaledSecondLe, hab, ψ, a, ha, -, h⟩ :=
    Deduction2.ZetaDivisibility.CoverStatement.exists_kummer_realization_avoiding hn hζ c hc ∅ (by simp)
  exact ⟨L, hOneLeITwo, hAlphaLe, hOneLeSecond, hScaledSecondLe, hab, ψ, a, ha, h⟩

end

end Deduction2.ZetaDivisibility
