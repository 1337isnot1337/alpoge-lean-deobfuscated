/- Reading edition
Shows that elements of the chart prime have valuation below one and that a discrete
nontrivial centre corresponds to a height one prime, yielding that model centres are
divisorial.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace model_centers_divisorial

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ImportedModel L K} {b : Fin (X.M + 1)}

theorem mem_valuation_subring_iff_mem_local_ring {O : ValuationSubring K} {q : PrimeSpectrum (X.chart2 b)}
    (hO : (O : Set K) = X.localRing2 b q) (y : K) : y ∈ O ↔ y ∈ X.localRing2 b q := by
  rw [← SetLike.mem_coe, hO]

theorem prime_mem_valuation_lt_one {O : ValuationSubring K} {q : PrimeSpectrum (X.chart2 b)}
    (hO : (O : Set K) = X.localRing2 b q) {s : X.chart2 b} (hs : s ∈ q.asIdeal)
    (h0 : (s : K) ≠ 0) : O.valuation (s : K) < 1 := by
  have h1 : O.valuation (s : K) ≤ 1 :=
    (O.valuation_le_one_iff _).2 ((mem_valuation_subring_iff_mem_local_ring hO _).2 (mem_local_ring_of_mem_chart q s.2))
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hinv : (s : K)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, heq, inv_one]
  obtain ⟨t, ht, hMem174⟩ := (mem_valuation_subring_iff_mem_local_ring hO _).1 hinv
  have htEq4 : t = ⟨_, hMem174⟩ * s := Subtype.ext (by
    change (t : K) = (t : K) * (s : K)⁻¹ * (s : K)
    field_simp)
  exact ht (htEq4 ▸ q.asIdeal.mul_mem_left _ hs)

theorem exists_valuation_eq_uniformizer_pow {O : ValuationSubring K} {π : K} (hπ : IsDiscreteUniformizer O π) {g : K} (hg : g ≠ 0)
    (hgMem17 : g ∈ O) : ∃ n : ℕ, O.valuation g = O.valuation π ^ n := by
  obtain ⟨j, hj⟩ := hπ.2 g hg
  have hPiLtOne : O.valuation π < 1 := hπ.1.valuation_lt_one
  have hPiNe : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1.1
  have hg1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 hgMem17
  have hj0 : 0 ≤ j := by
    by_contra hneg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
    have : O.valuation g = (O.valuation π ^ (m + 1))⁻¹ := by
      rw [hj, hm, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hlt : O.valuation π ^ (m + 1) < 1 := pow_lt_one' hPiLtOne (Nat.succ_ne_zero m)
    rw [this] at hg1
    have hmul := mul_le_mul' hg1 (le_refl (O.valuation π ^ (m + 1)))
    rw [inv_mul_cancel₀ (pow_ne_zero _ hPiNe), one_mul] at hmul
    exact absurd hmul (not_le.2 hlt)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  exact ⟨n, by rw [hj, zpow_natCast]⟩

theorem center_prime_height_one {O : ValuationSubring K} {π : K} {q : PrimeSpectrum (X.chart2 b)}
    (hπ : IsDiscreteUniformizer O π) (hO : (O : Set K) = X.localRing2 b q) (htop : O ≠ ⊤) :
    q.asIdeal.height = 1 := by
  have hbot : q.asIdeal ≠ ⊥ := by
    intro hq
    refine htop (top_unique fun y _ => ?_)
    obtain ⟨a, s, ha, hs, hs0, rfl⟩ := exists_eq_div_of_mem_chart X b y
    refine (mem_valuation_subring_iff_mem_local_ring hO _).2 ⟨⟨s, hs⟩, fun h => hs0 ?_, ?_⟩
    · rw [hq, Ideal.mem_bot] at h
      exact congrArg Subtype.val h
    · change s * (a / s) ∈ X.chart2 b
      rwa [mul_div_cancel₀ _ hs0]
  have hHeightOne : ∀ p : Ideal (X.chart2 b), p.IsPrime → p < q.asIdeal → p = ⊥ := by
    intro p hp hpq
    by_contra hp0
    obtain ⟨g, hgp, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    obtain ⟨s, hsq, hsNotMem⟩ := SetLike.exists_of_lt hpq
    have hgNe : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hs0 : (s : K) ≠ 0 := fun h => hsNotMem ((Subtype.ext h : s = 0) ▸ p.zero_mem)
    have hValSLe : O.valuation (s : K) ≤ O.valuation π := (hπ.1.2 _).1 (prime_mem_valuation_lt_one hO hsq hs0)
    obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_pow hπ hgNe ((mem_valuation_subring_iff_mem_local_ring hO _).2 (mem_local_ring_of_mem_chart q g.2))
    have hmem : (s : K) ^ n / g ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, hn,
        div_le_one₀ (zero_lt_iff.2 (by rw [← hn]; exact (Valuation.ne_zero_iff _).2 hgNe))]
      exact pow_le_pow_left' hValSLe n
    obtain ⟨t, ht, hMem174⟩ := (mem_valuation_subring_iff_mem_local_ring hO _).1 hmem
    have htEq4 : t * s ^ n = ⟨_, hMem174⟩ * g := Subtype.ext (by
      change (t : K) * (s : K) ^ n = (t : K) * ((s : K) ^ n / g) * g
      field_simp)
    have hTsMem : t * s ^ n ∈ p := htEq4 ▸ p.mul_mem_left _ hgp
    rcases hp.mem_or_mem hTsMem with h | h
    · exact ht (hpq.le h)
    · exact hsNotMem (hp.mem_of_pow_mem n h)
  refine le_antisymm ?_ ?_
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro p hp hpq
    rw [hHeightOne p hp hpq, Ideal.height_bot]
    exact zero_lt_one
  · exact Order.one_le_iff_ne_zero.2 fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)

end model_centers_divisorial

theorem model_centers_divisorial : CentersDivisorialStep := by
  intro hSC hSCAux hD L K _ _ _ _ X n O hn hX hP
  obtain ⟨htop, b, q, hO⟩ := hP
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨htop, b, q, hO⟩
  obtain ⟨O', hOSpec, hOCoe⟩ := hSCAux L K n (X.chart2 b) (hSC L K X n hn hX b) hn q
    (model_centers_divisorial.center_prime_height_one hπ hO htop)
  have hOEq : O' = O := SetLike.coe_injective (hOCoe.trans hO.symm)
  exact hOEq ▸ hOSpec

end ArithmeticCore.PluriformRegularity
