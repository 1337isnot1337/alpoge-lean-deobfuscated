/- Reading edition
Combines exceptional additive valuations, positive star valuations, and star invariant
bounds to establish minimality and component count formulas for Tate forms at primes p ≥
5.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

variable {p : ℕ} [Fact p.Prime]

private lemma pow_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma padic_dvd_iff_one_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) :
    (p : ℤ_[p]) ∣ x ↔ 1 ≤ x.valuation := by
  rw [← pow_dvd_iff_le_valuation hx, pow_one]

theorem tate_formulas_from_additive_cases : TateFormulasFromAdditiveCases := by
  intro hAdd hParam hThirdArg p _ hp W κ hΔ hW
  have hdvd := pow_dvd_iff_le_valuation hΔ
  have hDvd := padic_dvd_iff_one_le_valuation hΔ
  match κ, hW with
  | .importedTypeI n, ⟨hn, hn', hc⟩ =>
    have hWitness : W.Δ.valuation = n := by
      rw [hdvd] at hn hn'
      omega
    refine ⟨fun ⟨h4, h12⟩ => ?_, fun h => ?_, fun h _ => ?_, fun h hc₄ => ?_⟩
    · rcases hc with rfl | hc
      · rw [hdvd] at h12
        omega
      · exact hc (dvd_trans (dvd_pow_self _ (by norm_num)) h4)
    · rw [hDvd] at h
      simp only [KodairaSymbol2.componentCount2]
      omega
    · rw [hDvd] at h
      simp only [KodairaSymbol2.componentCount2]
      omega
    · rw [hDvd] at h
      rcases hc with rfl | hc
      · omega
      · exact absurd hc₄ hc
  | .importedTypeIStar (n + 1), ⟨hPowNotDvd2, hCheckComputable⟩ =>
    obtain ⟨hc₄, hWitness⟩ := hParam p hp W (n + 1) (by omega) hΔ hPowNotDvd2 hCheckComputable
    have h3 := (hThirdArg p W (n + 1) (by omega) hPowNotDvd2).2.2 (by omega)
    refine ⟨fun ⟨h4, _⟩ => h3 (dvd_trans (pow_dvd_pow _ (by norm_num)) h4), fun h => ?_,
      fun _ h => absurd hc₄ h, fun _ _ => ?_⟩
    · rw [hDvd] at h
      omega
    · simp only [KodairaSymbol2.componentCount2]
      omega
  | .importedTypeIStar 0, hW => ?_
  | .importedTypeII, hW => ?_
  | .importedTypeIII, hW => ?_
  | .importedTypeIV, hW => ?_
  | .importedTypeIVStar, hW => ?_
  | .importedTypeIIIStar, hW => ?_
  | .importedTypeIIStar, hW => ?_
  all_goals
    obtain ⟨hc₄, hWitness⟩ := hAdd p hp W _ (by simp) (by simp) hΔ hW
    simp only [KodairaSymbol2.componentCount2] at hWitness ⊢
    refine ⟨fun ⟨_, h12⟩ => ?_, fun h => ?_, fun _ h => absurd hc₄ h, fun _ _ => by omega⟩
    · rw [hdvd] at h12
      omega
    · rw [hDvd] at h
      omega

end ArithmeticResults.ConductorCount2
