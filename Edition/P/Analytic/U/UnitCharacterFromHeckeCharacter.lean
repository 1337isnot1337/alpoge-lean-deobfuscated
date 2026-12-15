/- Reading edition
Defines the part of an ideal prime to a finite set, proves its multiplicativity, and
builds a unit character matching a Hecke character on the avoiding part of principal
ideals.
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

open UniqueFactorizationMonoid in
private def primeToPart (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  open scoped Classical in ((normalizedFactors I).filter (fun P => P ∉ S)).prod

private lemma isMaximal_of_mem_normalizedFactors {I P : Ideal (𝓞 K)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : P.IsMaximal := by
  have hpr : P.IsPrime :=
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
  have hNonzero : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
  exact Ideal.isMaximal_of_isPrime_of_ne_bot P hNonzero

private lemma primeToPart_mul2 (S : Finset (Ideal (𝓞 K))) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (hIndexJ : J ≠ ⊥) : primeToPart S (I * J) = primeToPart S I * primeToPart S J := by
  classical
  unfold primeToPart
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hIndexJ, Multiset.filter_add,
    Multiset.prod_add]

private lemma primeToPart_top2 (S : Finset (Ideal (𝓞 K))) : primeToPart S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  classical
  unfold primeToPart
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private lemma primeToPart_supported_mul_avoiding (S : Finset (Ideal (𝓞 K))) {A B : Ideal (𝓞 K)} (hI : A * B ≠ ⊥)
    (hA : SupportedOnPrimes K S A) (hB : AvoidsPrimes K S B) : primeToPart S (A * B) = B := by
  classical
  have hANeBot : A ≠ ⊥ := by rintro rfl; simp at hI
  have hB0 : B ≠ ⊥ := by rintro rfl; simp at hI
  rw [primeToPart_mul2 S hANeBot hB0]
  have h1 : primeToPart S A = ⊤ := by
    unfold primeToPart
    have : (UniqueFactorizationMonoid.normalizedFactors A).filter (fun P => P ∉ S) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro P hP
      simp only [not_not]
      exact hA P (isMaximal_of_mem_normalizedFactors hP)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    simp
  have h2 : primeToPart S B = B := by
    unfold primeToPart
    have : (UniqueFactorizationMonoid.normalizedFactors B).filter (fun P => P ∉ S) =
        UniqueFactorizationMonoid.normalizedFactors B := by
      rw [Multiset.filter_eq_self]
      intro P hP hPProp
      exact hB P hPProp (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    exact Ideal.prod_normalizedFactors_eq_self hB0
  rw [h1, h2, Ideal.top_mul]

private lemma primeToPart_ne_bot (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : primeToPart S I ≠ ⊥ := by
  classical
  unfold primeToPart
  refine Multiset.prod_ne_zero_of_prime _ ?_
  intro P hP
  exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1

private lemma primeToPart_avoids (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) : AvoidsPrimes K S (primeToPart S I) := by
  classical
  intro p hp hle
  unfold primeToPart at hle
  obtain ⟨Q, hQ, hQp⟩ := ((hS p hp).isPrime.multiset_prod_le).1 hle
  rw [Multiset.mem_filter] at hQ
  have hQMaximal := isMaximal_of_mem_normalizedFactors hQ.1
  have : Q = p := hQMaximal.eq_of_le (hS p hp).ne_top hQp
  exact hQ.2 (this ▸ hp)

theorem exists_unit_character_of_hecke (d : HeckeCharacter K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S) :
    ∃ δ : Kˣ →* ℂˣ, ∀ (x : 𝓞 K) (u : Kˣ) (A B : Ideal (𝓞 K)), (u : K) = (x : K) →
      Ideal.span {x} = A * B → SupportedOnPrimes K S A → AvoidsPrimes K S B → (δ u : ℂ) = d.toFun B := by
  classical
  have hNonzero : ∀ I : Ideal (𝓞 K), d.toFun (primeToPart S I) ≠ 0 := by
    intro I h0
    rw [d.eq_zero_iff _ (primeToPart_ne_bot S I), Ideal.isCoprime_iff_sup_eq] at h0
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h0
    exact primeToPart_avoids S hS I M (hsupp M hM (le_sup_right.trans hle)) (le_sup_left.trans hle)
  let g : 𝓞 K →* ℂ :=
    { toFun := fun x => if x = 0 then 0 else d.toFun (primeToPart S (Ideal.span {x}))
      map_one' := by
        simp only [one_ne_zero, ite_false, Ideal.span_singleton_one, primeToPart_top2, d.map_top]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ite_false]
        rw [← Ideal.span_singleton_mul_span_singleton,
          primeToPart_mul2 S (Ideal.span_singleton_eq_bot.not.2 hx) (Ideal.span_singleton_eq_bot.not.2 hy),
          d.map_mul] }
  have hg : ∀ y : nonZeroDivisors (𝓞 K), IsUnit (g y) := by
    intro y
    have hy : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    rw [isUnit_iff_ne_zero]
    show (if (y : 𝓞 K) = 0 then 0 else d.toFun (primeToPart S (Ideal.span {(y : 𝓞 K)}))) ≠ 0
    simp only [hy, ↓reduceIte]
    exact hNonzero _
  let F : K →* ℂ := (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift hg
  refine ⟨Units.map F, ?_⟩
  intro x u A B hSpec hAB hA hB
  have hx : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using hSpec)
  have hSpanNeBot : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  rw [Units.coe_map, hSpec, RingOfIntegers.coe_eq_algebraMap]
  have hF : F (algebraMap (𝓞 K) K x) = g x :=
    (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift_eq hg x
  rw [hF]
  show (if x = 0 then 0 else d.toFun (primeToPart S (Ideal.span {x}))) = d.toFun B
  simp only [hx, ↓reduceIte]
  rw [hAB, primeToPart_supported_mul_avoiding S (hAB ▸ hSpanNeBot) hA hB]

end

end Deduction2.ZetaDivisibility.CoverStatement
