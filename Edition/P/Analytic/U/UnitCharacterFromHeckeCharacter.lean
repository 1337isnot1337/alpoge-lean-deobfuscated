/- Reading edition
P.M01691 · How does a Hecke character on ideals induce a multiplicative character on Kˣ?

In project-zeros, let d : HeckeCharacter K (P.M33870, line 18) and let S : Finset (Ideal (𝓞 K))
consist of maximal ideals (hS) containing every maximal ideal with d.modulus ≤ p (hsupp). Neither
d.realSignPlaces = ∅ nor finite order on d is assumed. The main theorem
exists_unit_character_of_hecke (w658857, source lines 85–130) constructs a homomorphism
δ : Kˣ →* ℂˣ such that whenever x : 𝓞 K, u : Kˣ, and A, B : Ideal (𝓞 K) satisfy (u : K) = x,
(x) = A · B, SupportedOnPrimes K S A, and AvoidsPrimes K S B (P.M63431, lines 23–27), we have
(δ u : ℂ) = d.toFun B. Here x ≠ 0 is not an extra hypothesis; it follows from u.ne_zero.

1. The prime-to-S part of an ideal (source lines 16–38). Defines primeToPart (w723038, lines
   17–18) as the product of the multiset (normalizedFactors I).filter (· ∉ S) (for I = ⊥ this is
   the empty product ⊤). Proves every normalized factor is maximal
   (isMaximal_of_mem_normalizedFactors, w727969, lines 20–25), multiplicativity on nonzero ideals
   I, J ≠ ⊥ (primeToPart_mul2, w626038, lines 27–32), and primeToPart S ⊤ = ⊤ (primeToPart_top2,
   w455199, lines 34–38).
2. Filtering a splitting and avoiding S (source lines 40–83). If A · B ≠ ⊥ with
   SupportedOnPrimes K S A and AvoidsPrimes K S B, then A has no factors outside S and B has all
   factors outside S, so primeToPart S (A · B) = B (primeToPart_supported_mul_avoiding, w573260,
   lines 40–65). Always primeToPart S I ≠ ⊥ (primeToPart_ne_bot, w032409, lines 67–72), even for
   I = ⊥, and by hS it satisfies AvoidsPrimes K S (primeToPart_avoids, w887211, lines 74–83): any
   p ∈ S containing the product contains a filtered maximal factor Q, forcing Q = p.
3. Monoid homomorphism on 𝓞 K (source lines 90–109). By hsupp and primeToPart_avoids, every
   primeToPart S I is coprime to d.modulus, so d.toFun (primeToPart S I) ≠ 0 by d.eq_zero_iff
   (lines 90–94). Set g : 𝓞 K →* ℂ to send 0 to 0 and x ≠ 0 to d.toFun (primeToPart S (x))
   (lines 95–109), splitting on x = 0 and y = 0 for map_mul and otherwise applying
   primeToPart_mul2 and d.map_mul.
4. Localization to Kˣ and evaluation (source lines 110–130). Every y ∈ nonZeroDivisors (𝓞 K)
   satisfies g y ≠ 0, hence IsUnit (g y) in ℂ, so IsLocalization.toLocalizationMap.lift yields
   F : K →* ℂ and δ := Units.map F : Kˣ →* ℂˣ (lines 110–118). Given (u : K) = x and (x) = A · B,
   u ≠ 0 implies x ≠ 0 and (x) ≠ ⊥, so δ u = g x = d.toFun (primeToPart S (A · B)) = d.toFun B
   (lines 119–130).

Sanity check: take K = ℚ, S = {(2)}, and d((m)) = χ₄(|m|) for the nontrivial character χ₄ mod 4
(d.modulus = (4), d.realSignPlaces = {∞}, since a ≡ 1 mod 4 gives χ₄(|a|) = sign a). For x = ±12
and (12) = (4)(3) with (4) supported on S and (3) avoiding S, δ(12) = δ(−12) = d((3)) = −1 (note
δ(−1) = d((1)) = 1), and for u = 3/5 localization gives δ(3/5) = g(3)/g(5) = (−1)/1 = −1.

Used by P.M86045.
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
      intro P hP hPMemS
      exact hB P hPMemS (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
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
  intro x u A B huEqX hAB hA hB
  have hx : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using huEqX)
  have hSpanNeBot : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  rw [Units.coe_map, huEqX, RingOfIntegers.coe_eq_algebraMap]
  have hF : F (algebraMap (𝓞 K) K x) = g x :=
    (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift_eq hg x
  rw [hF]
  show (if x = 0 then 0 else d.toFun (primeToPart S (Ideal.span {x}))) = d.toFun B
  simp only [hx, ↓reduceIte]
  rw [hAB, primeToPart_supported_mul_avoiding S (hAB ▸ hSpanNeBot) hA hB]

end

end Deduction2.ZetaDivisibility.CoverStatement
