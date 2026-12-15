/- Reading edition
Lifts a Frobenius prime of the cyclic fixed field with prime absolute norm and avoiding
the different to a prime with the prescribed Frobenius upstairs.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CyclicFixedFieldsAndClassDensities
import P.Analytic.F.FrobeniusAtUnramifiedPrimes
import P.SpecialSubvarieties.C.CountingPrimesAboveFrobeniusClasses

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem exists_frobenius_lift_of_prime_norm {σ : Gal(L/K)} (w : HeightOneSpectrum (𝓞 (cyclicFixedField σ)))
    (hw : w ∈ frobeniusPrimes (automorphismOverFixedField σ)) (hp : (Ideal.absNorm w.asIdeal).Prime)
    (hd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 (cyclicFixedField σ))) :
    ∃ Q ∈ boundedFrobeniusPrimesAbove σ (Ideal.absNorm w.asIdeal), primeBelow2 (cyclicFixedField σ) Q = w := by
  obtain ⟨Q, hQPrime, hQLiesOver, hIE, hFE⟩ := hw
  have hw1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    rw [dvd_differentIdeal_iff, not_not] at hd
    exact w.asIdeal.ramificationIdx_eq_one ℤ
  have hRamificationIdxFixedEqOne : Q.ramificationIdx (𝓞 (cyclicFixedField σ)) = 1 :=
    (inertia_trivial_iff_unramified (K := cyclicFixedField σ) (L := L)).mp hIE
  have : Q.LiesOver w.asIdeal := ⟨hQLiesOver.symm⟩
  have hRamificationIdxIntEqOne : Q.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal Q, hw1, hRamificationIdxFixedEqOne]
  have hRamificationIdxKEqOne : Q.ramificationIdx (𝓞 K) = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q
    rw [hRamificationIdxIntEqOne] at h
    exact (mul_eq_one.mp h.symm).2
  have hIK : Q.inertia Gal(L/K) = ⊥ := inertia_trivial_iff_unramified.mpr hRamificationIdxKEqOne
  have hvw : w.asIdeal.under (𝓞 K) = Q.under (𝓞 K) := by rw [← hQLiesOver, Ideal.under_under]
  have : w.asIdeal.LiesOver (Q.under (𝓞 K)) := ⟨hvw.symm⟩
  have hN : Ideal.absNorm (Q.under (𝓞 K)) = Ideal.absNorm w.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)) w.asIdeal
    exact ((hp.pow_eq_iff).mp h).1
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) =
      Nat.card (𝓞 (cyclicFixedField σ) ⧸ Q.under (𝓞 (cyclicFixedField σ))) := by
    rw [hQLiesOver, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, hN]
  have hArithFrobAt : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    have h := hFE x
    rw [hcard]
    convert h using 2
    exact RingOfIntegers.ext (automorphismOverFixedField_apply σ (x : L)).symm
  refine ⟨⟨Q, hQPrime.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, ⟨hIK, hArithFrobAt, ?_⟩, ?_⟩
  · show (Ideal.absNorm (Q.under (𝓞 K)) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
    rw [hN]
  · exact HeightOneSpectrum.ext hQLiesOver

end

end Chebotarev
end Deduction2
