import SzpiroRationals.Conductor

/-!
# Conductor exponents from the three local facts

Reading edition of project 10, `P.M15595`. `exponentBounds_of_tateData` proves
`TateDataImpliesExponentBounds`: under `OggFormula`, `TateNormalFormExists` and
`AdditiveDiscValuationBound`, the conductor exponent of a globally minimal integral `W` with
`Δ ≠ 0` is `0` at primes not dividing `Δ`, `1` at primes dividing `Δ` but not `c₄`, and
between `2` and `2 + v_p(1728)` at primes dividing both.

Fix `p`. `TateNormalFormExists` gives a change of variables `C` over `ℤ_[p]` with `u = 1` that
puts `W` in the Tate form of a symbol `κ`. Since `u = 1`, the new model has the same `Δ` and
`c₄`, and it is a model of the rational curve over `ℚ_[p]`. `OggFormula` then gives
`f + componentCount κ = v(Δ) + 1`.

* If `κ = I₀`, then `p ∤ Δ`, `v(Δ) = 0` and `componentCount κ = 1`, so `f = 0`.
* If `κ = Iₙ` with `n > 0`, then `p ∤ c₄`, `v(Δ) = n` and `componentCount κ = n`, so
  `f = 1`.
* Otherwise `AdditiveDiscValuationBound` gives `p ∣ c₄` and
  `componentCount κ + 1 ≤ v(Δ) ≤ componentCount κ + 1 + v_p(1728)`, so
  `2 ≤ f ≤ 2 + v_p(1728)`, and `p ∣ Δ` since `v(Δ) ≥ 1`.

The private lemmas of the source are public here so that the checker can compare their types.
-/

namespace SzpiroRationals

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

-- Project 10 · P.M15595 · lines 12–13
/-- `p` divides an integer `k` in `ℤ_[p]` exactly when it divides `k` in `ℤ`. -/
lemma prime_dvd_intCast_iff {k : ℤ} : (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]

-- Project 10 · P.M15595 · lines 15–21
/-- If `p ^ n` divides `x` and `p ^ (n + 1)` does not, then `x` has valuation `n`. -/
lemma valuation_eq_of_exact_pow_dvd {x : ℤ_[p]} {n : ℕ} (hn : (p : ℤ_[p]) ^ n ∣ x)
    (hn' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn' (dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx] at hn hn'
  omega

-- Project 10 · P.M15595 · lines 23–27
/-- A nonzero `x` of valuation at least `1` is divisible by `p`. -/
lemma prime_dvd_of_one_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    (p : ℤ_[p]) ∣ x := by
  rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  exact h

-- Project 10 · P.M15595 · lines 29–37
/-- After any change of variables over `ℤ_[p]`, the integral equation `W` is still a model of
the rational curve `W` over `ℚ_[p]`. -/
lemma isModelOf_variableChange_baseChange (W : WeierstrassCurve ℤ) (C : VariableChange ℤ_[p]) :
    IsModelOf (C • W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]), ?_⟩
  have h : (W.baseChange ℚ).baseChange ℚ_[p] =
      (W.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp only [baseChange, map_map]
    congr 1
  rw [h, map_variableChange]
  rfl

-- Project 10 · P.M15595 · lines 39–71
/-- The first step of the comparison: `OggFormula`, `TateNormalFormExists` and
`AdditiveDiscValuationBound` imply `MinimalModelConductorExponentBounds`. -/
theorem exponentBounds_of_tateData : TateDataImpliesExponentBounds := by
  intro hOgg hTate hAdd W p _ hΔ hW f hf
  obtain ⟨C, κ, hu, hκ⟩ := hTate W p hΔ hW
  have hΔC : (C • W.baseChange ℤ_[p]).Δ = W.Δ := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have hc₄C : (C • W.baseChange ℤ_[p]).c₄ = W.c₄ := by
    simp [variableChange_c₄, hu, baseChange, map_c₄]
  have hE : ((W.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have hogg := hOgg p _ hE _ κ (isModelOf_variableChange_baseChange W C) hκ
  rw [← hf] at hogg
  have hdvdΔ : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ∣ W.Δ := by
    rw [hΔC, prime_dvd_intCast_iff]
  have hdvdc₄ : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).c₄ ↔ (p : ℤ) ∣ W.c₄ := by
    rw [hc₄C, prime_dvd_intCast_iff]
  by_cases hI : ∃ n, κ = .typeI n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h₁, h₂, h₃⟩ := hκ
    have hval := valuation_eq_of_exact_pow_dvd h₁ h₂
    simp only [KodairaSymbol.componentCount] at hogg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hpΔ : ¬ (p : ℤ) ∣ W.Δ := fun h ↦ h₂ (by simpa using hdvdΔ.2 h)
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h hpΔ, fun h ↦ absurd h hpΔ⟩
    · have hpΔ : (p : ℤ) ∣ W.Δ := hdvdΔ.1 ((dvd_pow_self _ hn.ne').trans h₁)
      have hpc : ¬ (p : ℤ) ∣ W.c₄ := fun h ↦ h₃.resolve_left hn.ne' (hdvdc₄.2 h)
      exact ⟨fun h ↦ absurd hpΔ h, fun _ _ ↦ by omega, fun _ h ↦ absurd h hpc⟩
  · push Not at hI
    have hΔC0 : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := by
      rw [hΔC]
      exact_mod_cast hΔ
    obtain ⟨hc, hlo, hhi⟩ := hAdd p _ κ hΔC0 hκ hI
    have hpΔ : (p : ℤ) ∣ W.Δ := hdvdΔ.1 (prime_dvd_of_one_le_valuation hΔC0 (by omega))
    exact ⟨fun h ↦ absurd hpΔ h, fun _ h ↦ absurd (hdvdc₄.1 hc) h, fun _ _ ↦ by omega⟩

end SzpiroRationals
