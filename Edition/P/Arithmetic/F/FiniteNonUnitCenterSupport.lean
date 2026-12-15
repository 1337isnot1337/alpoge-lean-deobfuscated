/- Reading edition
Shows prime elements of a chart have non-integral inverses and generate minimal primes,
then deduces that only finitely many model centres give non-unit valuation to a chosen
pair.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace finite_support_of_discrete

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ImportedModel L K} {b : Fin (X.M + 1)}

theorem inv_not_mem_local_ring {q : PrimeSpectrum (X.chart2 b)} {g : X.chart2 b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : (g : K)⁻¹ ∉ X.localRing2 b q := by
  rintro ⟨s, hs, h⟩
  apply hs
  have hs' : s = g * ⟨_, h⟩ := Subtype.ext (by push_cast; field_simp)
  rw [hs']
  exact q.asIdeal.mul_mem_right _ hg

theorem valuation_lt_one_of_mem_prime {O : ValuationSubring K} {q : PrimeSpectrum (X.chart2 b)}
    (hO : (O : Set K) = X.localRing2 b q) {g : X.chart2 b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : O.valuation (g : K) < 1 := by
  by_contra hlt
  push Not at hlt
  apply inv_not_mem_local_ring hg0 hg
  rw [← hO, SetLike.mem_coe]
  exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hlt)

theorem valuation_eq_one_of_not_mem_prime {O : ValuationSubring K} {q : PrimeSpectrum (X.chart2 b)}
    (hO : (O : Set K) = X.localRing2 b q) {s : X.chart2 b} (hs : s ∉ q.asIdeal) :
    O.valuation (s : K) = 1 := by
  have h1 : (s : K) ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact mem_local_ring_of_mem_chart q s.2
  have h2 : (s : K)⁻¹ ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact inv_mem_local_ring_of_not_mem_prime hs
  have hValOneLe := (O.valuation_le_one_iff _).2 h1
  have h2' := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation (s : K) * O.valuation (s : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (ne_zero_of_notMem hs), map_one]
  refine le_antisymm hValOneLe ?_
  calc (1 : _) = O.valuation (s : K) * O.valuation (s : K)⁻¹ := hm.symm
    _ ≤ O.valuation (s : K) * 1 := mul_le_mul_right h2' _
    _ = O.valuation (s : K) := mul_one _

theorem span_minimal_prime {O : ValuationSubring K} {q : PrimeSpectrum (X.chart2 b)}
    (hO : (O : Set K) = X.localRing2 b q) {π : K} (hπ : IsDiscreteUniformizer O π) {g : X.chart2 b}
    (hg0 : (g : K) ≠ 0) (hg : g ∈ q.asIdeal) : (Ideal.span {g}).IsMinimalPrime q.asIdeal := by
  refine ⟨⟨q.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hg⟩, fun p hp hpq => ?_⟩
  let P : PrimeSpectrum (X.chart2 b) := ⟨p, hp.1⟩
  have hPLeQ : P ≤ q := hpq
  have hGMemP : g ∈ P.asIdeal := hp.2 (Ideal.mem_span_singleton_self g)
  intro c hc
  by_contra hcp
  have hc0 : (c : K) ≠ 0 := ne_zero_of_notMem (q := P) hcp
  have hvc : O.valuation (c : K) < 1 := valuation_lt_one_of_mem_prime hO hc0 hc
  obtain ⟨j, hj⟩ := hπ.2 g hg0
  have hValCLePi : O.valuation (c : K) ≤ O.valuation π := (hπ.1.2 c).1 hvc
  have hPiLeOne : O.valuation π ≤ 1 := hπ.1.valuation_lt_one.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, O.valuation (c : K) ^ N ≤ O.valuation (g : K) := by
    rcases Int.eq_nat_or_neg j with ⟨N, rfl | rfl⟩
    · exact ⟨N, by rw [hj, zpow_natCast]; exact pow_le_pow_left₀ zero_le hValCLePi N⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, hj, zpow_neg, zpow_natCast]
      have hpos : 0 < O.valuation π ^ N :=
        pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ.1.1)) N
      exact (one_le_inv₀ hpos).2 (pow_le_one₀ zero_le hPiLeOne)
  have hg1 : 0 < O.valuation (g : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
  have hw : (c : K) ^ N / g ∈ O :=
    (O.valuation_le_one_iff _).1 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN hg1.le)
  have h1 : (c : K)⁻¹ ∈ X.localRing2 b P := inv_mem_local_ring_of_not_mem_prime hcp
  have h2 : (c : K) ^ N / g ∈ X.localRing2 b P := by
    apply local_ring_antitone hPLeQ
    rw [← hO]; exact hw
  have he : (g : K)⁻¹ = (c : K)⁻¹ ^ N * ((c : K) ^ N / g) := by
    rw [inv_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero N hc0), one_div]
  exact inv_not_mem_local_ring (q := P) hg0 hGMemP (he ▸ (compare_of_coordinate_dependence P).mul_mem ((compare_of_coordinate_dependence P).pow_mem h1 N) h2)

theorem finite_chart_valuations_nonunit_pair (hD : ModelDivisorHasUniformizerAndConstants) (X : ImportedModel L K) (b : Fin (X.M + 1)) {g h : K}
    (hg : g ∈ X.chart2 b) (hh : h ∈ X.chart2 b) (hg0 : g ≠ 0) (hhNe3 : h ≠ 0) :
    {O : ValuationSubring K | O ≠ ⊤ ∧ ∃ q : PrimeSpectrum (X.chart2 b),
      (O : Set K) = X.localRing2 b q ∧ (O.valuation g ≠ 1 ∨ O.valuation h ≠ 1)}.Finite := by
  have : IsNoetherianRing (X.chart2 b) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let F : Set (Ideal (X.chart2 b)) :=
    (Ideal.span {(⟨g, hg⟩ : X.chart2 b)}).minimalPrimes ∪
      (Ideal.span {(⟨h, hh⟩ : X.chart2 b)}).minimalPrimes
  have hF : F.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  let f : Ideal (X.chart2 b) → Set K :=
    fun I => {y | ∃ s : X.chart2 b, s ∉ I ∧ (s : K) * y ∈ X.chart2 b}
  refine ((hF.image f).preimage SetLike.coe_injective.injOn).subset ?_
  rintro O ⟨hONeTop, q, hO, hWitness⟩
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨hONeTop, b, q, hO⟩
  refine ⟨q.asIdeal, ?_, hO.symm⟩
  by_cases hgq : (⟨g, hg⟩ : X.chart2 b) ∈ q.asIdeal
  · exact Or.inl (span_minimal_prime hO hπ hg0 hgq)
  by_cases hhMem3 : (⟨h, hh⟩ : X.chart2 b) ∈ q.asIdeal
  · exact Or.inr (span_minimal_prime hO hπ hhNe3 hhMem3)
  exact (hWitness.elim (· (valuation_eq_one_of_not_mem_prime hO hgq)) (· (valuation_eq_one_of_not_mem_prime hO hhMem3))).elim

end finite_support_of_discrete

theorem finite_support_of_discrete : UniformizerReduction := by
  intro hD L K _ _ _ X a ha
  choose g h hg hh hhNe3 hgh using fun b => exists_eq_div_of_mem_chart X b a
  have hg0 : ∀ b, g b ≠ 0 := fun b h0 => ha (by rw [hgh b, h0, zero_div])
  refine (Set.finite_iUnion fun b =>
    finite_support_of_discrete.finite_chart_valuations_nonunit_pair hD X b (hg b) (hh b) (hg0 b) (hhNe3 b)).subset ?_
  rintro O ⟨⟨hONeTop, b, q, hO⟩, hWitness⟩
  refine Set.mem_iUnion.2 ⟨b, hONeTop, q, hO, ?_⟩
  by_contra hc
  push Not at hc
  exact hWitness (by rw [hgh b, map_div₀, hc.1, hc.2, div_one])

end ArithmeticCore.PluriformRegularity
