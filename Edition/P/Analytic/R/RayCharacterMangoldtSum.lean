/- Reading edition
Summing twisted Mangoldt functions over all ray class quotient characters isolates prime
powers in the trivial ray norm class, weighted by the quotient size and logarithm of the
norm.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayCharacterOrthogonality
import P.Analytic.H.HeckeMangoldtAndCompletedZeta

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
theorem finsum_twistedMangoldt_rayCharacters (hm : m ≠ ⊥) [Finite (RayNormQuotient K M m)] (n : ℕ) :
    ∑ᶠ χ : RayNormQuotient K M m →* ℂˣ, (rayCharacterToHecke hm χ).twistedMangoldt n =
      ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
            rayNormRelation K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (RayNormQuotient K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
  have : IsCancelMul (RayNormQuotient K M m) := isCancelMul_rayNormQuotient K M m
  have : Finite (RayNormQuotient K M m →* ℂˣ) := finite_complex_characters
  let : Fintype (RayNormQuotient K M m →* ℂˣ) := Fintype.ofFinite _
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
      (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
  set S := hfin.toFinset with hS
  have hsupp : ∀ (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v k, f v k ≠ 0 → Ideal.absNorm v.asIdeal ^ k = n) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ (S : Set _) := by
    intro f hf v hvSupport
    rw [Function.mem_support] at hvSupport
    obtain ⟨k, hk, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvSupport
    have hOneLeK14 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heq := hf v k hTermNeZero
    rw [hS, Set.Finite.coe_toFinset]
    show Ideal.absNorm v.asIdeal ≤ n
    rw [← heq]
    exact Nat.le_self_pow (by omega) _
  have hL : ∀ χ : RayNormQuotient K M m →* ℂˣ, (rayCharacterToHecke hm χ).twistedMangoldt n =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (rayCharacterToHecke hm χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
          else 0 := by
    intro χ
    unfold HeckeCharacter.twistedMangoldt
    exact finsum_eq_sum_of_support_subset _
      (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))
  rw [finsum_eq_sum_of_support_subset _
    (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))]
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl (fun χ _ => hL χ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hOneLeK14 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hSumEq := finsum_rayCharacter_pow_prime (M := M) hm v k hOneLeK14
  rw [finsum_eq_sum_of_fintype] at hSumEq
  by_cases hA : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [hA, ↓reduceIte, true_and]
    rw [← Finset.sum_mul, hSumEq]
    split_ifs <;> simp
  · simp [hA]

end ResidueRing

end RayNormReciprocity

end Deduction2
