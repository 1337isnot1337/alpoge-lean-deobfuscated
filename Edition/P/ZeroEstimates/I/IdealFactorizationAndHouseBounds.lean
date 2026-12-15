/- Reading edition
Derives prime ideal membership, exclusion from squares and distinct primes, and
divisibility from principal ideal factorizations, then bounds the house of a congruence
quotient.
-/

module

public import P.ZeroEstimates.S.SplitPrimeWellRoundedGenerators
public import P.ZeroEstimates.I.InfinitePlaceGridAndHouseBounds

@[expose] public section

namespace ZeroEstimates.HasUniformBoxBound

open NumberField

variable {L : Type*} [Field L] [NumberField L]

theorem mem_of_span_eq_ideal_mul {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (h : Ideal.span {π} = 𝔓 * 𝔪) :
    π ∈ 𝔓 := by
  have hle : Ideal.span {π} ≤ 𝔓 := h ▸ (Ideal.mul_le_left : 𝔓 * 𝔪 ≤ 𝔓)
  exact (Ideal.span_singleton_le_iff_mem 𝔓).mp hle

theorem not_mem_prime_sq_of_span_eq_mul {P m₀ : ℕ} (hP : P.Prime) (hm : 0 < m₀) (hmLtP : m₀ < P)
    {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (hPMem2 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L))
    (h : Ideal.span {π} = 𝔓 * 𝔪) (hmDvd : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : π ∉ 𝔓 ^ 2 := by
  intro hπ
  have hPNeBot : 𝔓 ≠ ⊥ := prime_over_ne_bot hP hPMem2
  have h1 : 𝔓 ^ 2 ∣ 𝔓 * 𝔪 := by
    rw [Ideal.dvd_iff_le, ← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hπ
  rw [pow_two, mul_dvd_mul_iff_left hPNeBot] at h1
  exact natCast_not_mem_primesOver_of_lt hP hPMem2 hm hmLtP (Ideal.le_of_dvd h1 (natCast_mem_of_dvd_span hmDvd))

theorem not_mem_of_distinct_prime_norms {P Q m₀ : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hm : 0 < m₀)
    (hmLtP : m₀ < P) (hPQ : P ≠ Q) {𝔓 𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (hPMem2 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) (hAbsNormP : Ideal.absNorm 𝔓 = P)
    (hQPrime3 : 𝔔.IsPrime) (hAbsNormQ : Ideal.absNorm 𝔔 = Q) (h : Ideal.span {H} = 𝔔 * 𝔪)
    (hmDvd : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : H ∉ 𝔓 := by
  intro hH
  have hp : 𝔓.IsPrime := hPMem2.1
  have hle : 𝔔 * 𝔪 ≤ 𝔓 := by
    rw [← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hH
  rcases hp.mul_le.mp hle with h1 | h1
  · have hQNeBot : 𝔔 ≠ ⊥ := by
      rintro rfl
      rw [Ideal.absNorm_bot] at hAbsNormQ
      exact hQ.ne_zero hAbsNormQ.symm
    have heq : 𝔔 = 𝔓 := (hQPrime3.isMaximal hQNeBot).eq_of_le hp.ne_top h1
    rw [heq, hAbsNormP] at hAbsNormQ
    exact hPQ hAbsNormQ
  · exact natCast_not_mem_primesOver_of_lt hP hPMem2 hm hmLtP (h1 (natCast_mem_of_dvd_span hmDvd))

theorem dvd_modulus_mul_of_mem_ideal {m₀ : ℕ} {𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (h : Ideal.span {H} = 𝔔 * 𝔪) (hmDvd : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) :
    ∀ x ∈ 𝔔, H ∣ (m₀ : 𝓞 L) * x := by
  intro x hx
  rw [← Ideal.mem_span_singleton, h, mul_comm 𝔔 𝔪]
  exact Ideal.mul_mem_mul (natCast_mem_of_dvd_span hmDvd) hx

theorem exists_congruence_quotient_house_le {m₀ : ℕ} (hm : 0 < m₀) {π H : 𝓞 L} {t : ℝ}
    (hq : Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) π =
      Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) H)
    (hh : house ((π - H : 𝓞 L) : L) ≤ m₀ * t) :
    ∃ w : 𝓞 L, π = H + m₀ * w ∧ house (w : L) ≤ t := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, by rw [← hw]; ring, ?_⟩
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  have ht : 0 ≤ t := (mul_nonneg_iff_of_pos_left hm').mp ((house_nonneg _).trans hh)
  rw [ZeroEstimates.house_le_iff_forall_embedding_norm_le ht]
  intro φ
  have h2 := (ZeroEstimates.house_le_iff_forall_embedding_norm_le (by positivity)).mp hh φ
  rw [hw] at h2
  push_cast at h2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 hm'

end ZeroEstimates.HasUniformBoxBound
