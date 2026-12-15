/- Reading edition
Proves ideal-membership and non-divisibility lemmas for integer ideals and constructs
almost-prime algebraic-integer generators of split primes in a Galois number field with
balanced complex embeddings and bounded auxiliary ideal norm.
-/

module

public import P.ZeroEstimates.S.SplitPrimeFrobeniusCounting
public import P.ZeroEstimates.B.BalancedIdealElementsInNumberFields

@[expose] public section

namespace ZeroEstimates

open NumberField

variable {L : Type*} [Field L] [NumberField L]

omit [NumberField L] in
theorem natCast_mem_of_dvd_span {𝔪 : Ideal (𝓞 L)} {m : ℕ}
    (h : 𝔪 ∣ Ideal.span {(m : 𝓞 L)}) : (m : 𝓞 L) ∈ 𝔪 :=
  Ideal.le_of_dvd h (Ideal.subset_span rfl)

theorem natCast_not_mem_primesOver_of_lt {Q m : ℕ} (hQ : Q.Prime) {𝔓 : Ideal (𝓞 L)}
    (hPMem2 : 𝔓 ∈ (Ideal.span {(Q : ℤ)}).primesOver (𝓞 L)) (hm : 0 < m) (hMLtQ : m < Q) :
    (m : 𝓞 L) ∉ 𝔓 := by
  intro hmem
  have := hPMem2.2
  have h := Ideal.over_def 𝔓 (Ideal.span {(Q : ℤ)})
  have hu : (m : ℤ) ∈ 𝔓.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]
    exact hmem
  rw [← h, Ideal.mem_span_singleton] at hu
  have := Int.le_of_dvd (by exact_mod_cast hm) hu
  omega

variable (L) in
theorem exists_balanced_splitPrime_generator [IsGalois ℚ L] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ∈ splitPrimes L, ∃ (𝔓 𝔪 : Ideal (𝓞 L)) (π : 𝓞 L),
      𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ Ideal.absNorm 𝔓 = P ∧
      Ideal.span {π} = 𝔓 * 𝔪 ∧ Ideal.absNorm 𝔪 ≤ ⌊C⌋₊ ∧
      𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} ∧
      ∀ σ : L →+* ℂ, c * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
        ‖σ (π : L)‖ ≤ C * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, C, hc, hC, h⟩ := ZeroEstimates.Field.exists_balanced_ideal_element L
  refine ⟨c, C, hc, hC, fun P hP => ?_⟩
  have hPp : P.Prime := hP.1
  have := span_nat_prime_is_maximal hPp
  obtain ⟨𝔓, hPMem2⟩ : ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have hn := (absNorm_eq_and_not_dvd_discr hP hPMem2).1
  obtain ⟨π, -, -, hσ, 𝔪, hIdealData, hnorm, hdvd⟩ := h 𝔓 (prime_over_ne_bot hPp hPMem2)
  refine ⟨𝔓, 𝔪, π, hPMem2, hn, hIdealData, Nat.le_floor hnorm, hdvd, fun σ => ?_⟩
  rw [← hn]
  exact hσ σ

end ZeroEstimates
