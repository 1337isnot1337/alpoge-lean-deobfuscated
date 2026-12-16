/- Reading edition
Establishes that pulling back ternary forms by a homogeneous self-map matches each prime
with a prime divisor criterion and preserves relative primality, using integrality and
injectivity of the pullback.
-/

import P.AdditionalResults.D.DynamicalPrimeReductionStatements
import P.AdditionalResults.P.PullbackSquarefreenessAndJacobianDivisors
import P.AdditionalResults.V.ValuationsFieldDegreesAndSpecialization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial IntermediateField ArithmeticBackground Matrix
open BoundContext (embed2 translateWitt defectIdeal Over IsValuationCenter)
noncomputable section

theorem pullback_prime_coprime_properties : PullbackPrimeFacts := by
  refine ⟨fun κ _ _ N f => ⟨fun p hp => ?_, fun a b h => isRelPrime_map_of_integral f.pull.toRingHom f.pull_injective f.pull_is_integral h⟩,
    fun κ Ω _ _ _ _ _ _ f _ x hx alg => ?_⟩
  · haveI := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    obtain ⟨q, hq, hq'⟩ := (Ideal.comap_isPrime f.pull.toRingHom (Ideal.span {p})).exists_mem_prime_of_ne_bot (by
      obtain ⟨χ, hm, h⟩ := f.pull_is_integral p
      obtain ⟨i, h1, h2⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hp.ne_zero (Ideal.mem_span_singleton_self p)
        hm.ne_zero h
      exact fun e => h1 (e.le h2))
    have h1 : p ∣ f.pull q := Ideal.mem_span_singleton.1 hq
    have h2 : ∀ a, p ∣ f.pull a ↔ q ∣ a := fun a => ⟨fun h => by_contra fun hn => hp.not_unit
      (isRelPrime_map_of_integral f.pull.toRingHom f.pull_injective f.pull_is_integral (hq'.irreducible.isRelPrime_iff_not_dvd.2 hn) h1 h),
      fun h => h1.trans (map_dvd _ h)⟩
    refine ⟨q, hq', fun h => ?_, h2⟩
    obtain ⟨U, hU, hU'⟩ := f.exists_coord_dual_dvd_pull h
    exact hU.of_dvd3 ((h2 U).1 hU')
  · obtain ⟨τ, hτ⟩ := BoundContext.D.isAut_unipotent_real (k := κ) (y := x) (y' := f.map_mem2 x) (by
      rw [defectIdeal, defectIdeal, (RingHom.injective_iff_ker_eq_bot _).1 hx, eq_comm, eq_bot_iff]
      exact fun A hA => (map_eq_zero_iff _ f.pull_injective).1 (hx.eq_zero_of_aeval_eq_zero _ ((f.aeval_pull x A).trans hA)))
    refine ⟨τ, τ.bijective, fun l => ⟨hx, alg, ?_⟩⟩
    induction l with
    | zero => exact fun i => (aeval_X x i).symm
    | succ l ih =>
      intro i
      rw [pow_succ, AlgHom.mul_apply, show (τ : Ω →ₐ[κ] Ω) (x i) = aeval x (f.F i) from congrFun hτ i, comp_aeval_apply,
        funext ih]
      exact ((f.pow l).aeval_pull x (f.F i)).symm

end
end SupplementaryConditions.TraceForms
