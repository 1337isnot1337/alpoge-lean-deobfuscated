/- Reading edition
For abelian Galois extensions, shows unramified primes have trivial inertia, the chosen
Frobenius satisfies the arithmetic Frobenius property at every prime above, and equals any
such element.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem frobenius_eq_of_isArithFrob {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (Q : Ideal (𝓞 L))
    [Q.IsMaximal] (hInertiaBot : Q.inertia Gal(L/K) = ⊥) (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    arithmeticFrobeniusOrOne K L (Q.under (𝓞 K)) = σ := by
  classical
  have hex : ∃ σ : Gal(L/K), ∃ Q' : Ideal (𝓞 L), Q'.IsMaximal ∧ Q'.under (𝓞 K) = Q.under (𝓞 K) ∧
      IsArithFrobAt (𝓞 K) σ Q' := ⟨σ, Q, inferInstance, rfl, hσ⟩
  rw [arithmeticFrobeniusOrOne, dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', hQPrimeMaximal, hConjugate, hσ'⟩ := hex.choose_spec
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hQPrimeIsPrime : Q'.IsPrime := hQPrimeMaximal.isPrime
  open scoped Pointwise in
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) Q Q'
    hConjugate.symm
  open scoped Pointwise in
  have hc : IsArithFrobAt (𝓞 K) (τ * σ * τ⁻¹) (τ • Q) := hσ.conj τ
  have hcs : τ * σ * τ⁻¹ = σ := by rw [hab τ σ, mul_inv_cancel_right]
  rw [hcs, ← hτ] at hc
  have hmem := hσ'.mul_inv_mem_inertia hc
  open scoped Pointwise in
  have hInertiaBot2 : Q'.inertia Gal(L/K) = ⊥ := by
    rw [hτ, Ideal.inertia_smul, hInertiaBot, Subgroup.map_bot]
  rw [hInertiaBot2, Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem

theorem inertia_eq_bot_of_unramified {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {p : Ideal (𝓞 K)} (hp : ¬ isRamifiedPrime K L p)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hQ : Q.under (𝓞 K) = p) : Q.inertia Gal(L/K) = ⊥ := by
  by_contra h
  exact hp ⟨Q, inferInstance, hQ, h⟩

theorem isArithFrob_frobenius {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hUnramified2 : ¬ isRamifiedPrime K L p) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hQ : Q.under (𝓞 K) = p) : IsArithFrobAt (𝓞 K) (arithmeticFrobeniusOrOne K L p) Q := by
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have : Finite ((𝓞 L) ⧸ Q) := inferInstance
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have hInertiaBot := inertia_eq_bot_of_unramified hUnramified2 Q hQ
  subst hQ
  rw [frobenius_eq_of_isArithFrob hab Q hInertiaBot σ hσ]
  exact hσ

end

end RayNormReciprocity

end Deduction2
