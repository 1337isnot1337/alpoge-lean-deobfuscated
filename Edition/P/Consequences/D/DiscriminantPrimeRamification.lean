/- Reading edition
Shows that every rational prime dividing a number field’s discriminant lies below a prime
ideal with ramification index greater than one.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisData
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField

private lemma rat_integers_unramified_at (q : Ideal (𝓞 ℚ)) [q.IsPrime] :
    Algebra.IsUnramifiedAt ℤ q := by
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) := Algebra.FormallyUnramified.of_surjective
    (Algebra.ofId ℤ (𝓞 ℚ)) (fun x => ⟨Rat.ringOfIntegersEquiv x, by
      apply Rat.ringOfIntegersEquiv.injective; simp⟩)
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime q)

theorem exists_ramified_prime_of_dvd_discr {F : Type} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) (h : (l : ℤ) ∣ discr F) :
    ∃ P : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ P.asIdeal ∧
      1 < P.asIdeal.ramificationIdx (𝓞 ℚ) := by
  have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have h' := mt (not_dvd_discr_iff_forall_liesOver F (𝓞 F) hp).mpr (not_not.mpr h)
  push Not at h'
  obtain ⟨P, hPPrime, hPl, hPSpec⟩ := h'
  have hlMemP : (l : 𝓞 F) ∈ P := by
    have : (l : ℤ) ∈ P.under ℤ := hPl.over ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  have hPNeBot : P ≠ ⊥ := fun hb => by
    rw [hb, Ideal.mem_bot, Nat.cast_eq_zero] at hlMemP
    exact hl.ne_zero hlMemP
  have he1 : P.ramificationIdx ℤ ≠ 1 := fun he => hPSpec (Ideal.ramificationIdx_eq_one_iff.mp he)
  have he : 1 < P.ramificationIdx ℤ := by
    have := Ideal.ramificationIdx_pos P ℤ
    omega
  have : Algebra.IsUnramifiedAt ℤ (P.under (𝓞 ℚ)) := rat_integers_unramified_at _
  have hq : (P.under (𝓞 ℚ)).ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one _ ℤ
  have ht := Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 ℚ)) P
  rw [hq, one_mul] at ht
  exact ⟨⟨P, hPPrime.isPrime, hPNeBot⟩, hlMemP, ht ▸ he⟩

end ArithmeticResults.DegreeTheory
