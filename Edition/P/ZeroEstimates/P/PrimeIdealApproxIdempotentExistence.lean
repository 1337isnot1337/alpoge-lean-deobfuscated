/- Reading edition
Proves the existence of an algebraic integer congruent to one modulo a prime power 𝔓^N and
vanishing modulo the Nth power of every other prime ideal above P.
-/

module
public import Mathlib

@[expose] public section

open NumberField

namespace ZeroEstimates.Field

variable {L : Type*} [Field L] [NumberField L]

theorem exists_approx_idempotent_at_prime {P : ℕ} (hP : P.Prime) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hPMem2 : (P : 𝓞 L) ∈ 𝔓) (N : ℕ) :
    ∃ ε : 𝓞 L, ε - 1 ∈ 𝔓 ^ N ∧
      ∀ ideal2 : Ideal (𝓞 L), ideal2.IsPrime → (P : 𝓞 L) ∈ ideal2 → ideal2 ≠ 𝔓 → ε ∈ ideal2 ^ N := by
  classical
  have hP0 : (P : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne_zero
  have hSpanPNeBot : Ideal.span {(P : 𝓞 L)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(P : 𝓞 L)})).toFinset
  have hPrimeMemOfContains : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P : 𝓞 L) ∈ Q → Q ∈ s := fun Q hQ hPQ =>
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hSpanPNeBot).mpr
      ⟨hQ, (Ideal.span_singleton_le_iff_mem _).mpr hPQ⟩)
  have hPrimeIdealMem : 𝔓 ∈ s := hPrimeMemOfContains 𝔓 inferInstance hPMem2
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ => N)
    (fun Q hQ => UniqueFactorizationMonoid.prime_of_normalized_factor Q
      (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ hij => hij) (fun Q => if (Q : Ideal (𝓞 L)) = 𝔓 then 1 else 0)
  refine ⟨ε, by simpa using hε 𝔓 hPrimeIdealMem, fun Q hQ hPQ hQCond => ?_⟩
  simpa [hQCond] using hε Q (hPrimeMemOfContains Q hQ hPQ)

end ZeroEstimates.Field
