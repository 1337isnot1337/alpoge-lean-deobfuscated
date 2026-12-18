/- Reading edition
Shows that among all twists of a Hecke character by realized Galois characters of an
abelian extension, exactly one is principal when the base-changed character is principal,
and none otherwise.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.I.InjectivityOfGaloisRealization
import P.Analytic.L.LiftOfInverseTwistIsPrincipal
import P.Analytic.P.PrincipalLiftHasPrincipalTwist

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

omit [NumberField K] in
private lemma is_coprime_of_maximal_of_not_le (p m : Ideal (𝓞 K)) (hp : p.IsMaximal) (hm : ¬ m ≤ p) :
    IsCoprime p m := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra hNonzero
  exact hm (le_sup_right.trans_eq (hp.eq_of_le hNonzero le_sup_left).symm)

private lemma twisted_principal_inverse_at_prime (c e f : HeckeCharacter K)
    (he : ∀ I, e.toFun I = c.toFun I * f.toFun I) (hp : e.IsPrincipalCharacter) (p : Ideal (𝓞 K))
    (hMax7 : p.IsMaximal) (hle : ¬ c.modulus * f.modulus ≤ p) :
    c.toFun p * f.toFun p = 1 ∧ c.toFun p ≠ 0 := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hMax7 (RingOfIntegers.not_isField K)
  have h1 : ¬ c.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
  have h2 : ¬ f.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
  have hc : c.toFun p ≠ 0 := fun h ↦ ((c.eq_zero_iff p hp0).mp h) (is_coprime_of_maximal_of_not_le p c.modulus hMax7 h1)
  have hf : f.toFun p ≠ 0 := fun h ↦ ((f.eq_zero_iff p hp0).mp h) (is_coprime_of_maximal_of_not_le p f.modulus hMax7 h2)
  have hNonzero : e.toFun p ≠ 0 := by rw [he]; exact mul_ne_zero hc hf
  have hcop : IsCoprime p e.modulus := by
    by_contra h
    exact hNonzero ((e.eq_zero_iff p hp0).mpr h)
  refine ⟨?_, hc⟩
  rw [← he]
  exact hp p hp0 hcop

open scoped Classical in
theorem card_principal_twists_eq (hr : galoisCharacterRealization) (hhk : heckeAnalyticContinuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → HeckeCharacter K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (Chebotarev.realizingHeckeCharacter hr χ).toFun I) :
    ((Chebotarev.galoisCharacters K K').filter fun χ ↦ (d χ).IsPrincipalCharacter).card = if c'.IsPrincipalCharacter then 1 else 0 := by
  have key : ∀ χ, (d χ).IsPrincipalCharacter → ∃ a : Ideal (𝓞 K), a ≠ ⊥ ∧ ∀ p : Ideal (𝓞 K),
      p.IsMaximal → ¬ a ≤ p →
        c.toFun p * (Chebotarev.realizingHeckeCharacter hr χ).toFun p = 1 ∧ c.toFun p ≠ 0 := by
    intro χ hχ
    refine ⟨c.modulus * (Chebotarev.realizingHeckeCharacter hr χ).modulus, ?_, fun p hp hle ↦
      twisted_principal_inverse_at_prime c (d χ) _ (hd χ) hχ p hp hle⟩
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨c.modulus_ne_bot, (Chebotarev.realizingHeckeCharacter hr χ).modulus_ne_bot⟩
  split_ifs with h
  · obtain ⟨χ, hχ⟩ := exists_principal_twist_of_lift_principal hr hhk hab c c' hc' d hd h
    rw [Finset.card_eq_one]
    refine ⟨χ, ?_⟩
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hψ⟩
      obtain ⟨a, ha, ha'⟩ := key χ hχ
      obtain ⟨b, hb, hb'⟩ := key ψ hψ
      refine galois_character_eq_of_realizations_agree hr hab ψ χ (a * b) ?_ fun p hp hle ↦ ?_
      · rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨ha, hb⟩
      · have h1 : ¬ a ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
        have h2 : ¬ b ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
        obtain ⟨e1, n1⟩ := ha' p hp h1
        obtain ⟨e2, -⟩ := hb' p hp h2
        exact mul_left_cancel₀ n1 (e2.trans e1.symm)
    · rintro rfl
      exact ⟨by simp [Chebotarev.galoisCharacters], hχ⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro χ _ hχ
    obtain ⟨a, ha, ha'⟩ := key χ hχ
    exact h (lift_isPrincipal_of_inverse_twist hr hhk hab c c' hc' χ a ha
      fun p hp hap ↦ (ha' p hp hap).1)

end

end Deduction2.ZetaDivisibility
