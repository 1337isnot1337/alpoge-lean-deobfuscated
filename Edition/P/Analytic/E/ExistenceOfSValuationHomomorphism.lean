/- Reading edition
Constructs a homomorphism from Kˣ to integer vectors indexed by S that records the p-adic
valuation of each nonzero algebraic integer at every prime of S.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem exists_sValuation_hom (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    ∃ V : Kˣ →* Multiplicative (S → ℤ), ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {x}) p.1 : ℤ) := by
  classical
  let w : S → IsDedekindDomain.HeightOneSpectrum (𝓞 K) := fun p =>
    ⟨p.1, (hS p.1 p.2).isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField (hS p.1 p.2) (RingOfIntegers.not_isField K)⟩
  have hSpanUnitNeZero : ∀ u : Kˣ, FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (u : K) ≠ 0 := fun u =>
    FractionalIdeal.spanSingleton_eq_zero_iff.not.mpr u.ne_zero
  refine ⟨MonoidHom.mk' (fun u : Kˣ => Multiplicative.ofAdd (fun p : S =>
      FractionalIdeal.count K (w p) (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
        (u : K)))) ?_, ?_⟩
  · intro a b
    apply Multiplicative.toAdd.injective
    funext p
    simp only [Units.val_mul, toAdd_ofAdd, toAdd_mul, Pi.add_apply]
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul K (w p) (hSpanUnitNeZero a) (hSpanUnitNeZero b)]
  · intro x u hXU p
    have hx : x ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by rw [hXU]; simp)
    have hSpanXNeZero : Ideal.span {x} ≠ 0 := by
      rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact hx
    rw [MonoidHom.mk'_apply, toAdd_ofAdd]
    rw [hXU, ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe K (w p) hSpanXNeZero]
    unfold RayNormReciprocity.NormIndex.primeMultiplicity
    congr 1
    show (Associates.mk p.1).count (Associates.mk (Ideal.span {x})).factors = _
    rw [Associates.factors_mk _ hSpanXNeZero,
      Associates.count_some (Associates.irreducible_mk.mpr (w p).irreducible),
      ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, Associates.map_subtype_coe_factors',
      UniqueFactorizationMonoid.factors_eq_normalizedFactors,
      ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal (𝓞 K)))]

end

end Deduction2.ZetaDivisibility.CoverStatement
