/- Reading edition
Combines integral model transfer, Tate form stability, and star bounds to prove that
sufficiently close coefficient pairs have equal local conductor exponents at 2 and 3.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting WeierstrassCurve

private theorem disc_polynomial_modEq {n A B A' B' : ℤ} (hA : A ≡ A' [ZMOD n])
    (hB : B ≡ B' [ZMOD n]) : discriminantForm A B ≡ discriminantForm A' B' [ZMOD n] :=
  ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private theorem valuation_eq_of_modEq_pow {p : ℕ} [Fact p.Prime] {a b : ℤ} {M : ℕ} (ha : a ≠ 0)
    (h : a ≡ b [ZMOD (p : ℤ) ^ M]) (hM : padicValInt p a < M) :
    b ≠ 0 ∧ padicValInt p b = padicValInt p a := by
  set k := padicValInt p a
  have hdiff : (p : ℤ) ^ (k + 1) ∣ b - a := (pow_dvd_pow _ hM).trans h.dvd
  have ha' : ¬ (p : ℤ) ^ (k + 1) ∣ a := fun hka => by
    rcases (padicValInt_dvd_iff _ _).1 hka with h0 | hle
    exacts [ha h0, by omega]
  have hb : (p : ℤ) ^ k ∣ b := by
    rw [show b = a + (b - a) by ring]
    exact (padicValInt_dvd a).add ((pow_dvd_pow _ k.le_succ).trans hdiff)
  have hb' : ¬ (p : ℤ) ^ (k + 1) ∣ b := fun hDvd => ha' <| by
    rw [show a = b - (b - a) by ring]
    exact hDvd.sub hdiff
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  rw [padicValInt_dvd_iff] at hb hb'
  exact ⟨hBNeZero, by omega⟩

private theorem padicInt_valuation_intCast {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := Padic.valuation_intCast (p := p) a
  rw [← PadicInt.coe_intCast, PadicInt.valuation_coe] at h
  exact_mod_cast h

private theorem le_valuation_of_pow_dvd2 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

private theorem valuation_sixteen_mul_le_add_four {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {D : ℤ}
    (hD : D ≠ 0) : padicValInt p (16 * D) ≤ padicValInt p D + 4 := by
  rw [padicValInt.mul (by norm_num) hD]
  have h : ¬ (p : ℤ) ^ 5 ∣ 16 := by
    rcases hp with rfl | rfl <;> norm_num
  rw [padicValInt_dvd_iff] at h
  omega

private theorem c4_divisibility_of_scaled_factor {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    {c : ℤ_[p]} (h : 48 * (p : ℤ_[p]) ^ 4 ∣ c) :
    (p : ℤ_[p]) ^ 7 ∣ c ∨ (p ≠ 2 ∧ (p : ℤ_[p]) ^ 3 ∣ c) := by
  rcases hp with rfl | rfl
  · exact Or.inl ((Dvd.intro 6 (by push_cast; ring)).trans h)
  · exact Or.inr ⟨by norm_num, (Dvd.intro 144 (by push_cast; ring)).trans h⟩

private theorem ogg_values_subset_of_congruence (hShortTransfer : ShortModelCongruenceTransfer) (hTateStable : TateFormCongruenceStability)
    (hSB : StarInvariantBounds) {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {A B A' B' : ℤ}
    (hD : discriminantForm A B ≠ 0) (hD' : discriminantForm A' B' ≠ 0)
    (hk : discriminantFactorValuation p A' B' = discriminantFactorValuation p A B)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * (discriminantFactorValuation p A B + 2))])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * (discriminantFactorValuation p A B + 2))]) :
    importedOggValues ((shortWeierstrassCurve A B).baseChange ℚ_[p]) ⊆
      importedOggValues ((shortWeierstrassCurve A' B').baseChange ℚ_[p]) := by
  rintro f ⟨W, κ, hW, hκ, hf⟩
  obtain ⟨hΔ, hc₄, hVal⟩ := hShortTransfer p A B W hD hW
  have hValLe : padicValInt p (16 * discriminantForm A B) ≤ discriminantFactorValuation p A B + 4 :=
    valuation_sixteen_mul_le_add_four hp hD
  obtain ⟨T, hSevenLe, hTPow, hT⟩ : ∃ T, 7 ≤ T ∧ (∀ n, κ = .importedTypeIStar n → n + 5 ≤ T) ∧
      (T = 7 ∨ T ≤ discriminantFactorValuation p A B + 3) := by
    cases κ with
    | importedTypeIStar n =>
      by_cases hn : n ≤ 2
      · exact ⟨7, le_rfl, fun m hm => (by cases hm; omega), Or.inl rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hdvd, h7, h3⟩ := hSB p W (m + 1) (by omega) hκ.1
      have hle : m + 1 + 6 ≤ W.Δ.valuation := le_valuation_of_pow_dvd2 hΔ hdvd
      have hValLeDisc : W.Δ.valuation ≤ padicValInt p (16 * discriminantForm A B) := by
        by_contra hlt
        rcases c4_divisibility_of_scaled_factor hp (hc₄ (by omega)) with h | ⟨h2, h⟩
        exacts [h7 h, h3 h2 h]
      exact ⟨m + 1 + 5, by omega, fun j hj => (by cases hj; omega), Or.inr (by omega)⟩
    | _ => exact ⟨7, le_rfl, fun _ h => (by cases h), Or.inl rfl⟩
  obtain ⟨W', hW', h₁, h₂, h₃, h₄, h₆, hReduced11⟩ :=
    hVal A' B' _ T hA hB (by omega) (by omega)
  have hd : (discriminantForm A B : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD
  have hd' : (discriminantForm A' B' : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD'
  have hDeltaNeZero : W'.Δ ≠ 0 := fun h0 => mul_ne_zero hΔ hd' (by rw [← hReduced11, h0, zero_mul])
  have hValEq : W'.Δ.valuation = W.Δ.valuation := by
    have h := congrArg PadicInt.valuation hReduced11
    rw [PadicInt.valuation_mul hDeltaNeZero hd, PadicInt.valuation_mul hΔ hd', padicInt_valuation_intCast,
      padicInt_valuation_intCast] at h
    have hk' : padicValInt p (discriminantForm A' B') = padicValInt p (discriminantForm A B) := hk
    omega
  exact ⟨W', κ, hW', hTateStable p W W' κ T hSevenLe hTPow h₁ h₂ h₃ h₄ h₆ hDeltaNeZero hValEq hΔ hκ, hValEq ▸ hf⟩

theorem small_prime_conductor_stability : SmallPrimeStabilityFromModelTransfer := by
  intro hShortTransfer hTateStable hSB p hp A B A' B' hD hA hB
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hD', hk⟩ := valuation_eq_of_modEq_pow hD (disc_polynomial_modEq hA hB)
    (show discriminantFactorValuation p A B < _ by omega)
  simp only [shortLocalConductorExponent, hprime, ↓reduceDIte, importedConductorExponent]
  congr 1
  refine (ogg_values_subset_of_congruence hShortTransfer hTateStable hSB hp hD hD' hk hA hB).antisymm
    (ogg_values_subset_of_congruence hShortTransfer hTateStable hSB hp hD' hD hk.symm ?_ ?_)
  · rw [show discriminantFactorValuation p A' B' = discriminantFactorValuation p A B from hk]
    exact hA.symm
  · rw [show discriminantFactorValuation p A' B' = discriminantFactorValuation p A B from hk]
    exact hB.symm

end ArithmeticResults.ConductorCount2
