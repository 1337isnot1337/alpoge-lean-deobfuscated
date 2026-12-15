/- Reading edition
Proves integral closedness of regular Noetherian domains by induction on local Krull
dimension and by combining localizations at and away from a principal prime.
-/

import P.Vojta.G.GeneralTypeDegeneracyStatements
import R.AdditionalResults.R.RegularLocalRingsAndParameterProducts

namespace ArithmeticCore.V.SchemeSetting2

open IsLocalRing

private theorem isRegularRing_localization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] [IsRegularRing R] :
    IsRegularRing S := by
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  refine isRegularRing_iff.mpr fun Q _ => ?_
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M)
    (Localization.AtPrime Q) Q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (Q.comap (algebraMap R S)).primeCompl
      (Localization.AtPrime (Q.comap (algebraMap R S))) (Localization.AtPrime Q)).toRingEquiv

private theorem exists_mem_maximalIdeal_notMem_sq (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : maximalIdeal R ≠ ⊥) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 := by
  by_contra! H
  refine h (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
    (IsNoetherian.noetherian _) ?_ ?_)
  · rw [smul_eq_mul, ← pow_two]
    exact H
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

private theorem integrallyClosed_at_principal_prime {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {x : R} [(Ideal.span {x}).IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime (Ideal.span {x})) := by
  have : IsDomain (Localization.AtPrime (Ideal.span {x})) :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)
  have : IsNoetherianRing (Localization.AtPrime (Ideal.span {x})) :=
    IsLocalization.isNoetherianRing (Ideal.span {x}).primeCompl _ inferInstance
  have hm : (maximalIdeal (Localization.AtPrime (Ideal.span {x}))).IsPrincipal :=
    ⟨⟨algebraMap R _ x, by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]⟩⟩
  have h := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (R := Localization.AtPrime (Ideal.span {x}))).out 5 4
  exact (h.mp hm).1

private theorem mem_range_of_two_denominators {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {x s r' : R} (hp : (Ideal.span {x}).IsPrime)
    (hs : s ∉ Ideal.span {x}) (hx : x ≠ 0) {a : K}
    (ha : a * algebraMap R K s = algebraMap R K r') :
    ∀ (k : ℕ) (r : R), a * algebraMap R K x ^ k = algebraMap R K r →
      a ∈ Set.range (algebraMap R K) := by
  intro k
  induction k with
  | zero => exact fun r hr => ⟨r, by simpa using hr.symm⟩
  | succ k ih =>
    intro r hr
    have hrs : r * s = r' * x ^ (k + 1) := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_mul, map_pow, ← hr, ← ha]
      ring
    have hmem : r * s ∈ Ideal.span {x} := by
      rw [hrs]
      exact Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self x) _ k.succ_pos)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ((hp.mem_or_mem hmem).resolve_right hs)
    refine ih t ?_
    have hx' : algebraMap R K x ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx
    apply mul_right_cancel₀ hx'
    rw [mul_assoc, ← pow_succ, hr, map_mul]

private theorem integrallyClosed_of_away_and_atPrime {R : Type*} [CommRing R] [IsDomain R]
    {x : R} [hp : (Ideal.span {x}).IsPrime] (hx0 : x ≠ 0)
    (hB : IsIntegrallyClosed (Localization.Away x))
    (hD : IsIntegrallyClosed (Localization.AtPrime (Ideal.span {x}))) :
    IsIntegrallyClosed R := by
  let S : Bool → Submonoid R := fun b =>
    bif b then Submonoid.powers x else (Ideal.span {x}).primeCompl
  have hS : ∀ b, S b ≤ nonZeroDivisors R := by
    intro b
    cases b
    · exact Ideal.primeCompl_le_nonZeroDivisors _
    · exact powers_le_nonZeroDivisors_of_noZeroDivisors hx0
  have hloc : ∀ b, IsIntegrallyClosed (Localization (S b)) := by
    intro b
    cases b
    · exact hD
    · exact hB
  refine IsIntegrallyClosed.of_iInf_eq_bot (K := FractionRing R)
    (fun b => Localization.subalgebra.ofField (FractionRing R) (S b) (hS b))
    (fun b => (hloc b).of_equiv
      (IsLocalization.algEquiv (S b) (Localization (S b)) _).toRingEquiv) ?_
  refine eq_bot_iff.mpr fun a ha => Algebra.mem_bot.mpr ?_
  rw [Algebra.mem_iInf] at ha
  have h1 : ∃ (r t : R) (_ : t ∈ Submonoid.powers x),
      a = algebraMap R (FractionRing R) r * (algebraMap R (FractionRing R) t)⁻¹ := ha true
  have h2 : ∃ (r t : R) (_ : t ∈ (Ideal.span {x}).primeCompl),
      a = algebraMap R (FractionRing R) r * (algebraMap R (FractionRing R) t)⁻¹ := ha false
  obtain ⟨r, t, ht, hr⟩ := h1
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp ht
  obtain ⟨r', s, hs, hr'⟩ := h2
  have hK : ∀ {u : R}, u ≠ 0 → algebraMap R (FractionRing R) u ≠ 0 := fun hu =>
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hu
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (zero_mem _)
  refine mem_range_of_two_denominators hp hs hx0 (r' := r') ?_ k r ?_
  · rw [hr', inv_mul_cancel_right₀ (hK hs0)]
  · rw [hr, map_pow, inv_mul_cancel_right₀ (pow_ne_zero _ (hK hx0))]

private theorem regular_local_normal_induction_step (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsRegularRing R]
    (ih : ∀ (S : Type) [CommRing S] [IsDomain S] [IsLocalRing S] [IsRegularRing S],
      ringKrullDim S < ringKrullDim R → IsIntegrallyClosed S) :
    IsIntegrallyClosed R := by
  by_cases hbot : maximalIdeal R = ⊥
  · exact (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField.instIsIntegrallyClosed
  obtain ⟨x, hxm, hx2⟩ := exists_mem_maximalIdeal_notMem_sq R hbot
  have : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
    IsRegularLocalRing.quotient_parameter_regular hxm hx2
  have : (Ideal.span {x}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.is_domain _)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (zero_mem _)
  refine integrallyClosed_of_away_and_atPrime hx0 ?_ integrallyClosed_at_principal_prime
  have : IsDomain (Localization.Away x) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have : IsRegularRing (Localization.Away x) :=
    isRegularRing_localization (Submonoid.powers x)
  refine IsIntegrallyClosed.of_localization_maximal fun Q _ _ => ?_
  have : IsDomain (Localization.AtPrime Q) :=
    IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  have : IsRegularRing (Localization.AtPrime Q) := isRegularRing_localization Q.primeCompl
  refine ih _ ?_
  have hQx : x ∉ Q.under R := fun h => Ideal.IsPrime.ne_top inferInstance
    (Ideal.eq_top_of_isUnit_mem Q h (IsLocalization.Away.algebraMap_isUnit x))
  have hlt : Q.under R < maximalIdeal R := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) ?_
    intro h
    rw [h] at hQx
    exact hQx hxm
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,
    ← IsLocalization.height_under (Submonoid.powers x) Q,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_lt_coe.mpr (Ideal.height_strict_mono_of_isPrime_of_isPrime hlt)

private theorem integrallyClosed_regular_local_domain (R : Type) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsRegularRing R] : IsIntegrallyClosed R := by
  suffices h : ∀ d : WithBot ℕ∞, ∀ (S : Type) [CommRing S] [IsDomain S] [IsLocalRing S]
      [IsRegularRing S], ringKrullDim S = d → IsIntegrallyClosed S from h _ R rfl
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    intro S _ _ _ _ hS
    exact regular_local_normal_induction_step S fun T _ _ _ _ hT => ih _ (hS ▸ hT) T rfl

theorem regular_implies_normal : RegularImpliesNormal := by
  intro A _ _ _ hreg
  have : IsRegularRing A := isRegularRing_iff.mpr fun P hP => hreg ⟨P, hP⟩
  refine IsIntegrallyClosed.of_localization_maximal fun P _ _ => ?_
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : IsRegularRing (Localization.AtPrime P) := isRegularRing_localization P.primeCompl
  exact integrallyClosed_regular_local_domain _

end ArithmeticCore.V.SchemeSetting2
