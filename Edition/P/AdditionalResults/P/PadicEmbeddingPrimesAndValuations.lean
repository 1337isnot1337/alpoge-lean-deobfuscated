/- Reading edition
Constructs the prime ideal induced by a p-adic embedding, relates its valuation to the
embedding norm and obtains a common residue exponent for units.
-/

import P.AdditionalResults.I.IntegralPadicNormExponentCondition

namespace AbelianVarietyArithmetic.ArithmeticAuxiliaries

open NumberField IsDedekindDomain WithZero
section Ultra
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {a b : Ω} {c : ℝ}

theorem norm_add_lt_of_lt (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem val_add_le (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_sub_lt_of_lt (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a - b‖ < c := by
  rw [sub_eq_add_neg]; exact norm_add_lt_of_lt ha (by rwa [norm_neg])

theorem norm_sub_le_of_le3 (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]; exact val_add_le ha (by rwa [norm_neg])

theorem norm_eq_of_norm_sub_lt (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  refine le_antisymm ?_ (not_lt.1 fun h' => ?_)
  · simpa using norm_sub_le_of_le3 (le_refl ‖a‖) h.le
  · simpa using norm_add_lt_of_lt h h'

theorem val_sum_le_log_card {ι : Type*} (s : Finset ι) {f : ι → Ω} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ c) (fun _ _ => val_add_le) (by simpa using hc) h

theorem norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) {f : ι → Ω} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c :=
  Finset.sum_induction f (fun x => ‖x‖ < c) (fun _ _ => norm_add_lt_of_lt) (by simpa using hc) h

theorem norm_le_one_of_integral (hx : IsIntegral ℤ a) : ‖a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := Ω))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

end Ultra

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_int_cast_eq_padic (n : ℤ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem norm_nat_cast_eq_padic (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem norm_prime_cast : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [norm_nat_cast_eq_padic, Padic.norm_p]

theorem one_lt_prime_cast2 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem norm_nat_cast_lt_one_iff_dvd {n : ℕ} : ‖(n : PadicAlgCl p)‖ < 1 ↔ p ∣ n := by
  rw [norm_nat_cast_eq_padic, Padic.norm_natCast_lt_one_iff]

variable {k : Type} [Field k] [NumberField k] (ι : k →+* PadicAlgCl p)

omit [NumberField k] in
theorem hStepLe3 (x : 𝓞 k) : ‖ι x‖ ≤ 1 := norm_le_one_of_integral (x.isIntegral_coe.map ι.toIntAlgHom)

def embeddingPrime : HeightOneSpectrum (𝓞 k) where
  asIdeal :=
    { carrier := {x | ‖ι x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖ι ((a + b : 𝓞 k) : k)‖ < 1
        push_cast
        rw [map_add]
        exact norm_add_lt_of_lt ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        change ‖ι ((a * b : 𝓞 k) : k)‖ < 1
        push_cast
        rw [map_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (hStepLe3 ι a) (norm_nonneg _) hb }
  isPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
    · have : ‖ι ((1 : 𝓞 k) : k)‖ < 1 := h
      simp at this
    · have h1 : ‖ι ((a * b : 𝓞 k) : k)‖ < 1 := h
      push_cast at h1
      rw [map_mul, norm_mul] at h1
      by_contra h2
      have ⟨h3, h4⟩ := not_or.1 h2
      exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))
  ne_bot := by
    intro h
    have h1 : ‖ι ((p : 𝓞 k) : k)‖ < 1 := by
      rw [show ((p : 𝓞 k) : k) = p from map_natCast (algebraMap (𝓞 k) k) p, map_natCast,
        norm_nat_cast_lt_one_iff_dvd]
    have h2 : (p : 𝓞 k) ∈ (⊥ : Ideal (𝓞 k)) := h ▸ h1
    exact hp.out.ne_zero (by exact_mod_cast Ideal.mem_bot.1 h2)

theorem mem_embedding_prime_iff {x : 𝓞 k} : x ∈ (embeddingPrime ι).asIdeal ↔ ‖ι x‖ < 1 := Iff.rfl

theorem not_mem_embedding_prime_iff {x : 𝓞 k} : x ∉ (embeddingPrime ι).asIdeal ↔ ‖ι x‖ = 1 := by
  rw [mem_embedding_prime_iff, not_lt]
  exact ⟨fun h => le_antisymm (hStepLe3 ι x) h, fun h => h.ge⟩

theorem nat_cast_mem_embedding_prime_iff {n : ℕ} : (n : 𝓞 k) ∈ (embeddingPrime ι).asIdeal ↔ p ∣ n := by
  rw [mem_embedding_prime_iff, show ((n : 𝓞 k) : k) = n from map_natCast (algebraMap (𝓞 k) k) n, map_natCast,
    norm_nat_cast_lt_one_iff_dvd]

theorem exists_unit_denom_of_valuation_le_one {z : k} (h : (embeddingPrime ι).valuation k z ≤ 1) :
    ∃ n d : 𝓞 k, ‖ι d‖ = 1 ∧ z * d = n := by
  obtain ⟨n, d, e⟩ := (embeddingPrime ι).exists_primeCompl_mul_eq_of_integer z h
  exact ⟨n, d, (not_mem_embedding_prime_iff ι).1 d.2, e⟩

theorem valuation_le_one_iff_norm_le_one {z : k} : (embeddingPrime ι).valuation k z ≤ 1 ↔ ‖ι z‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨n, d, hd, e⟩ := exists_unit_denom_of_valuation_le_one ι h
    have := hStepLe3 ι n
    rwa [← e, map_mul, norm_mul, hd, mul_one] at this
  · intro h
    by_contra h1
    have h2 : (embeddingPrime ι).valuation k z⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 h1)
    have hz : z ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨n, d, hd, e⟩ := exists_unit_denom_of_valuation_le_one ι h2.le
    have h3 : (embeddingPrime ι).valuation k (n : k) < 1 := by
      rw [← e, map_mul]
      exact mul_lt_one_of_lt_of_le h2 ((embeddingPrime ι).valuation_le_one d)
    have h4 : ‖ι n‖ < 1 := ((embeddingPrime ι).valuation_lt_one_iff_mem n).1 h3
    rw [← e, map_mul, norm_mul, hd, mul_one, map_inv₀, norm_inv,
      inv_lt_one₀ (norm_pos_iff.2 ((map_ne_zero ι).2 hz))] at h4
    exact absurd h (not_le.2 h4)

theorem exists_int_matrix_multiple {z : k} (h : ‖ι z‖ ≤ 1) : ∃ n d : 𝓞 k, ‖ι d‖ = 1 ∧ z * d = n :=
  exists_unit_denom_of_valuation_le_one ι ((valuation_le_one_iff_norm_le_one ι).2 h)

theorem norm_eq_of_valuation_eq {z w : k} (hw : w ≠ 0) (hz : z ≠ 0)
    (h : (embeddingPrime ι).valuation k z = (embeddingPrime ι).valuation k w) : ‖ι z‖ = ‖ι w‖ := by
  have key : ∀ {z w : k}, w ≠ 0 → (embeddingPrime ι).valuation k z = (embeddingPrime ι).valuation k w →
      ‖ι z‖ ≤ ‖ι w‖ := fun {z w} hw h => by
    have : ‖ι (z / w)‖ ≤ 1 := (valuation_le_one_iff_norm_le_one ι).1 (by
      rw [map_div₀, h, div_self ((map_ne_zero _).2 hw)])
    rwa [map_div₀, norm_div, div_le_one (norm_pos_iff.2 ((map_ne_zero ι).2 hw))] at this
  exact le_antisymm (key hw h) (key hz h.symm)

theorem norm_eq_uniformizer_norm_zpow {z π : k} (hπ : (embeddingPrime ι).valuation k π = exp (-1 : ℤ)) (hz : z ≠ 0) :
    ‖ι z‖ = ‖ι π‖ ^ (-log ((embeddingPrime ι).valuation k z)) := by
  have h0 : π ≠ 0 := by rintro rfl; simp at hπ; exact exp_ne_zero hπ.symm
  rw [← norm_zpow, ← map_zpow₀]
  refine norm_eq_of_valuation_eq ι (zpow_ne_zero _ h0) hz ?_
  rw [map_zpow₀, hπ, ← exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one,
    exp_log ((map_ne_zero _).2 hz)]

theorem valuation_of_mem_not_mem_sq {v : HeightOneSpectrum (𝓞 k)} {x : 𝓞 k} (h1 : x ∈ v.asIdeal)
    (h2 : x ∉ v.asIdeal ^ 2) : v.valuation k (x : k) = exp (-1 : ℤ) := by
  have h0 : v.intValuation x ≠ 0 := v.intValuation_ne_zero x (by rintro rfl; simp at h2)
  rw [← pow_one v.asIdeal, ← v.intValuation_le_pow_iff_mem] at h1
  rw [← v.intValuation_le_pow_iff_mem] at h2
  rw [show v.valuation k (x : k) = v.intValuation x from v.valuation_of_algebraMap x]
  rw [← exp_log h0, exp_le_exp] at h1 h2
  rw [← exp_log h0]
  congr 1
  omega

theorem unramified_bound_of_not_dvd_discr (h : ¬ (p : ℤ) ∣ discr k) : InertiaFixesTorsion k p := by
  intro ι z hz
  have h1 : (p : 𝓞 k) ∉ (embeddingPrime ι).asIdeal ^ 2 := by
    intro h2
    have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
    have h3 := pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) (embeddingPrime ι).asIdeal 2
      (by simpa using hp.out.ne_zero) (by
        rw [Ideal.map_span, Set.image_singleton, Ideal.dvd_span_singleton, map_natCast]; exact h2)
    have h4 : (discr k : 𝓞 k) ∈ (embeddingPrime ι).asIdeal := by
      simpa using Ideal.le_of_dvd h3 (discr_mem_differentIdeal k (𝓞 k))
    rw [mem_embedding_prime_iff, show ((discr k : 𝓞 k) : k) = discr k from map_intCast (algebraMap (𝓞 k) k) _,
      map_intCast, norm_int_cast_eq_padic, Padic.norm_intCast_lt_one_iff] at h4
    exact h h4
  have h2 := norm_eq_uniformizer_norm_zpow ι (valuation_of_mem_not_mem_sq ((nat_cast_mem_embedding_prime_iff ι).2 dvd_rfl) h1) hz
  rw [show ((p : 𝓞 k) : k) = p from map_natCast (algebraMap (𝓞 k) k) p, map_natCast, norm_prime_cast,
    inv_zpow'] at h2
  exact ⟨_, h2⟩

theorem exists_common_unit_residue_exponent : ∃ N : ℕ, N ≠ 0 ∧ ¬ p ∣ N ∧ p ∣ N + 1 ∧
    ∀ z : k, ‖ι z‖ = 1 → ‖ι z ^ N - 1‖ < 1 := by
  have := (embeddingPrime ι).isMaximal
  let _ := Ideal.Quotient.field (embeddingPrime ι).asIdeal
  have : Finite (𝓞 k ⧸ (embeddingPrime ι).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (embeddingPrime ι).ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ (embeddingPrime ι).asIdeal)
  have h1 : 1 < Fintype.card (𝓞 k ⧸ (embeddingPrime ι).asIdeal) := Fintype.one_lt_card
  have h2 : p ∣ Fintype.card (𝓞 k ⧸ (embeddingPrime ι).asIdeal) := by
    rw [← nat_cast_mem_embedding_prime_iff ι, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  set q := Fintype.card (𝓞 k ⧸ (embeddingPrime ι).asIdeal) with hq
  have h3 : ∀ x : 𝓞 k, ‖ι x‖ = 1 → ‖ι x ^ (q - 1) - 1‖ < 1 := by
    intro x hx
    have h4 := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk (embeddingPrime ι).asIdeal x)
      fun h => (not_mem_embedding_prime_iff ι).2 hx (Ideal.Quotient.eq_zero_iff_mem.1 h)
    rw [← map_pow, ← map_one (Ideal.Quotient.mk (embeddingPrime ι).asIdeal), Ideal.Quotient.eq,
      mem_embedding_prime_iff] at h4
    simpa using h4
  refine ⟨q - 1, by omega, fun h => ?_, by rwa [Nat.sub_add_cancel h1.le], fun z hz => ?_⟩
  · have := Nat.dvd_sub h2 h
    rw [show q - (q - 1) = 1 by omega, Nat.dvd_one] at this
    exact hp.out.ne_one this
  · obtain ⟨n, d, hd, e⟩ := exists_int_matrix_multiple ι hz.le
    have hn : ‖ι n‖ = 1 := by rw [← e, map_mul, norm_mul, hz, hd, mul_one]
    have h4 := norm_sub_lt_of_lt (h3 n hn) (h3 d hd)
    rw [← e, map_mul, show (ι z * ι d) ^ (q - 1) - 1 - (ι d ^ (q - 1) - 1) =
      (ι z ^ (q - 1) - 1) * ι d ^ (q - 1) by ring, norm_mul, norm_pow, hd, one_pow, mul_one] at h4
    exact h4

end AbelianVarietyArithmetic.ArithmeticAuxiliaries
