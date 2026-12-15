/- Reading edition
Applies the local conductor formula to the curve with discriminant −11⁵ and c4 = 496 to
show that its global conductor equals 11.
-/

module

public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

private def conductorElevenCurve : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private lemma conductor_eleven_curve_discr : conductorElevenCurve.Δ = -161051 := by
  simp [conductorElevenCurve, Δ, b₂, b₄, b₆, b₈]

private lemma conductor_eleven_curve_c_four : conductorElevenCurve.c₄ = 496 := by
  simp [conductorElevenCurve, c₄, b₂, b₄]

private lemma elevenCurve_baseChange_rat :
    conductorElevenCurve.baseChange ℚ = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [conductorElevenCurve]

private lemma valuation_eq_of_exact_pow_dvd {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) (h' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  have h₁ := (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)
  have h₂ := mt (PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).2
    (by rwa [Ideal.mem_span_singleton])
  omega

private lemma elevenCurve_condExp_formula (hConductorFormula : TateConductorComponentFormula) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : (p : ℤ) ^ n ∣ -161051) (hn' : ¬ (p : ℤ) ^ (n + 1) ∣ -161051)
    (hc : n = 0 ∨ ¬ (p : ℤ) ∣ 496) :
    importedConductorExponent ((conductorElevenCurve.baseChange ℚ).baseChange ℚ_[p]) + max n 1 = n + 1 := by
  have hΔ : (conductorElevenCurve.baseChange ℤ_[p]).Δ = ((-161051 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_Δ, conductor_eleven_curve_discr]
  have hc₄ : (conductorElevenCurve.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_c₄, conductor_eleven_curve_c_four]
  have hdvd : (p : ℤ_[p]) ^ n ∣ (conductorElevenCurve.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have hNotDvd2 : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (conductorElevenCurve.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have hReduction : IsTateForm2 (conductorElevenCurve.baseChange ℤ_[p]) (.importedTypeI n) := by
    refine ⟨hdvd, hNotDvd2, hc.imp_right fun h => ?_⟩
    rwa [hc₄, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
  have hBaseChange : IsModelOf2 (conductorElevenCurve.baseChange ℤ_[p])
      ((conductorElevenCurve.baseChange ℚ).baseChange ℚ_[p]) := by
    refine ⟨1, ?_⟩
    ext <;> simp [conductorElevenCurve] <;> norm_cast
  have hE : ((conductorElevenCurve.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simp [baseChange, map_Δ, conductor_eleven_curve_discr]
  simpa [KodairaSymbol2.componentCount2, valuation_eq_of_exact_pow_dvd hdvd hNotDvd2] using
    hConductorFormula p _ hE _ _ hBaseChange hReduction

theorem elevenCurve_conductor_of_local_formula : ExampleConductorOfLocalFormula := by
  intro hConductorFormula
  rw [ExampleConductorEleven, ← elevenCurve_baseChange_rat, ConductorCount2.importedConductor,
    finprod_eq_single _ ⟨11, by norm_num⟩]
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h := elevenCurve_condExp_formula hConductorFormula 11 5 (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
    simp only at h ⊢
    rw [show importedConductorExponent ((conductorElevenCurve.baseChange ℚ).baseChange ℚ_[11]) = 1 by omega,
      pow_one]
  · intro q hq
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hq' : (q : ℕ) ≠ 11 := fun h => hq (Subtype.ext h)
    have hNotDvd2 : ¬ ((q : ℕ) : ℤ) ∣ -161051 := by
      rw [Int.dvd_neg, show (161051 : ℤ) = ((11 ^ 5 : ℕ) : ℤ) by norm_num,
        Int.natCast_dvd_natCast]
      exact fun h => hq' ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).1 (q.2.dvd_of_dvd_pow h))
    have h := elevenCurve_condExp_formula hConductorFormula q 0 (by simp) (by simpa using hNotDvd2) (Or.inl rfl)
    rw [show importedConductorExponent ((conductorElevenCurve.baseChange ℚ).baseChange ℚ_[q]) = 0 by omega,
      pow_zero]

end ArithmeticResults
