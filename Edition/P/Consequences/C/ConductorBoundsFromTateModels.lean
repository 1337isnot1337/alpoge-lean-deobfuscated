/- Reading edition
Combines Tate model data with p-adic divisibility and valuation lemmas to derive conductor
bounds for integral Weierstrass curves.
-/

module
public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma padic_dvd_int_iff {k : ℤ} : (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]

private lemma valuation_eq_of_pow_dvd_not_succ_dvd {x : ℤ_[p]} {n : ℕ} (hn : (p : ℤ_[p]) ^ n ∣ x)
    (hn' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn' (dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx] at hn hn'
  omega

private lemma dvd_of_one_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    (p : ℤ_[p]) ∣ x := by
  rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  exact h

private lemma variable_change_is_padic_model (W : WeierstrassCurve ℤ) (C : VariableChange ℤ_[p]) :
    IsModelOf2 (C • W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]), ?_⟩
  have h : (W.baseChange ℚ).baseChange ℚ_[p] =
      (W.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp only [baseChange, map_map]
    congr 1
  rw [h, map_variableChange]
  rfl

theorem conductor_bounds_of_tate_data : ConductorBoundsOfTateData := by
  intro hConductorFormula hExistsChange hAdd W p _ hΔ hLocalMinimal f hf
  obtain ⟨C, κ, hu, hκ⟩ := hExistsChange W p hΔ hLocalMinimal
  have hDeltaEq : (C • W.baseChange ℤ_[p]).Δ = W.Δ := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have hC4Eq : (C • W.baseChange ℤ_[p]).c₄ = W.c₄ := by
    simp [variableChange_c₄, hu, baseChange, map_c₄]
  have hE : ((W.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have hChangedModel := hConductorFormula p _ hE _ κ (variable_change_is_padic_model W C) hκ
  rw [← hf] at hChangedModel
  have hPDvdDeltaIff : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ∣ W.Δ := by
    rw [hDeltaEq, padic_dvd_int_iff]
  have hPDvdC4Iff : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).c₄ ↔ (p : ℤ) ∣ W.c₄ := by
    rw [hC4Eq, padic_dvd_int_iff]
  by_cases hI : ∃ n, κ = .importedTypeI n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h₁, h₂, h₃⟩ := hκ
    have hCombined := valuation_eq_of_pow_dvd_not_succ_dvd h₁ h₂
    simp only [KodairaSymbol2.componentCount2] at hChangedModel
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hDvdDisc3 : ¬ (p : ℤ) ∣ W.Δ := fun h ↦ h₂ (by simpa using hPDvdDeltaIff.2 h)
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h hDvdDisc3, fun h ↦ absurd h hDvdDisc3⟩
    · have hDvdDisc3 : (p : ℤ) ∣ W.Δ := hPDvdDeltaIff.1 ((dvd_pow_self _ hn.ne').trans h₁)
      have hpc : ¬ (p : ℤ) ∣ W.c₄ := fun h ↦ h₃.resolve_left hn.ne' (hPDvdC4Iff.2 h)
      exact ⟨fun h ↦ absurd hDvdDisc3 h, fun _ _ ↦ by omega, fun _ h ↦ absurd h hpc⟩
  · push Not at hI
    have hDeltaNeZero : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := by
      rw [hDeltaEq]
      exact_mod_cast hΔ
    obtain ⟨hc, hlo, hhi⟩ := hAdd p _ κ hDeltaNeZero hκ hI
    have hDvdDisc3 : (p : ℤ) ∣ W.Δ := hPDvdDeltaIff.1 (dvd_of_one_le_valuation hDeltaNeZero (by omega))
    exact ⟨fun h ↦ absurd hDvdDisc3 h, fun _ h ↦ absurd (hPDvdC4Iff.1 hc) h, fun _ _ ↦ by omega⟩

end ArithmeticResults
