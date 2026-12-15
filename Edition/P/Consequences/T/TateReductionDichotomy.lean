/- Reading edition
Combines cusp normalization and coefficient improvements with a discriminant valuation
bound to reach either a Tate form or a model admitting further scaling.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma strict_change_refl (W : WeierstrassCurve ℤ_[p]) : IsStrictChange W W :=
  ⟨0, 0, 0, by rw [← VariableChange.one_def, one_smul]⟩

private lemma strict_change_trans {W W' W'' : WeierstrassCurve ℤ_[p]} (h : IsStrictChange W W')
    (h' : IsStrictChange W' W'') : IsStrictChange W W'' := by
  obtain ⟨r, s, t, rfl⟩ := h
  obtain ⟨r', s', t', rfl⟩ := h'
  refine ⟨r' + r, s' + s, t' + r' * s + t, ?_⟩
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def]

private lemma strict_change_preserves_disc {W W' : WeierstrassCurve ℤ_[p]}
    (h : IsStrictChange W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma pow_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma star_iteration_reaches_tate_form (hReduceStep : StarOrderSuccessor) (hStarBounds : StarInvariantBounds) (d : ℕ) :
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ_[p]), 1 ≤ n → HasStarOrders2 W n → W.Δ ≠ 0 →
      W.Δ.valuation < n + d →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (k : ℕ), IsStrictChange W W' ∧
        IsTateForm2 W' (.importedTypeIStar (k + 1)) := by
  induction d with
  | zero =>
    intro n W hn hW hΔ hWitness
    have := (pow_dvd_iff_le_valuation hΔ _).1 (hStarBounds p W n hn hW).1
    omega
  | succ d ih =>
    intro n W hn hW hΔ hWitness
    by_cases ht : SatisfiesStarCondition2 W n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨W, k, strict_change_refl W, hW, ht⟩
    · obtain ⟨W', hW', hModelSpec4⟩ := hReduceStep p W n hn hW ht
      have hDiscEq := strict_change_preserves_disc hW'
      obtain ⟨W'', k, hStrict, hk⟩ :=
        ih (n + 1) W' (by omega) hModelSpec4 (by rwa [hDiscEq]) (by rw [hDiscEq]; omega)
      exact ⟨W'', k, strict_change_trans hW' hStrict, hk⟩

theorem tate_dichotomy_from_reduction_steps : TateDichotomyFromReductionSteps := by
  intro hcusp hSplit hNonsplit hReduceStep hStarBounds p _ W hΔ
  have hTateStep : ∀ W' : WeierstrassCurve ℤ_[p], IsStrictChange W W' → ∀ κ, IsTateForm2 W' κ →
      ∃ W'' : WeierstrassCurve ℤ_[p], IsStrictChange W W'' ∧
        ((∃ κ, IsTateForm2 W'' κ) ∨ HasCoefficientOrders2 W'' 1 2 3 4 6) :=
    fun W' h κ hκ => ⟨W', h, Or.inl ⟨κ, hκ⟩⟩
  by_cases hAdditive6 : (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄
  swap
  · refine hTateStep W (strict_change_refl W) (.importedTypeI W.Δ.valuation)
      ⟨(pow_dvd_iff_le_valuation hΔ _).2 le_rfl, by rw [pow_dvd_iff_le_valuation hΔ]; omega, ?_⟩
    by_contra! h
    exact hAdditive6 ⟨by simpa using (pow_dvd_iff_le_valuation hΔ 1).2 (by omega), h.2⟩
  obtain ⟨W₁, h₁, hc⟩ := hcusp p W hAdditive6.1 hAdditive6.2
  by_cases h₆ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆
  swap
  · exact hTateStep W₁ h₁ .importedTypeII ⟨hc, h₆⟩
  by_cases h₈ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈
  swap
  · exact hTateStep W₁ h₁ .importedTypeIII ⟨hc, h₆, h₈⟩
  by_cases hB6Dvd3 : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆
  swap
  · exact hTateStep W₁ h₁ .importedTypeIV ⟨hc, h₆, h₈, hB6Dvd3⟩
  obtain ⟨W₂, h₂, ho₂⟩ := hSplit p W₁ hc h₆ h₈ hB6Dvd3
  replace h₂ := strict_change_trans h₁ h₂
  by_cases hd : (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 W₂
  swap
  · exact hTateStep W₂ h₂ (.importedTypeIStar 0) ⟨ho₂, hd⟩
  obtain ⟨W₃, h₃, hStrictChange⟩ := (hNonsplit p W₂).1 ho₂ hd
  replace h₃ := strict_change_trans h₂ h₃
  have hDiscPreserved : W₃.Δ = W.Δ := strict_change_preserves_disc h₃
  by_cases ha₂ : (p : ℤ_[p]) ^ 2 ∣ W₃.a₂
  swap
  · obtain ⟨starCurve, k, h₄, hk⟩ := star_iteration_reaches_tate_form hReduceStep hStarBounds W.Δ.valuation 1 W₃ le_rfl
      ⟨hStrictChange, ha₂⟩ (by rwa [hDiscPreserved]) (by rw [hDiscPreserved]; omega)
    exact hTateStep starCurve (strict_change_trans h₃ h₄) _ hk
  have hThirdOrders : HasCoefficientOrders2 W₃ 1 2 2 3 4 := ⟨hStrictChange.1, ha₂, hStrictChange.2.2⟩
  by_cases hb : (p : ℤ_[p]) ^ 5 ∣ W₃.b₆
  swap
  · exact hTateStep W₃ h₃ .importedTypeIVStar ⟨hThirdOrders, hb⟩
  obtain ⟨starCurve, h₄, hFourthStep⟩ := (hNonsplit p W₃).2 hThirdOrders hb
  replace h₄ := strict_change_trans h₃ h₄
  by_cases hA4Dvd2 : (p : ℤ_[p]) ^ 4 ∣ starCurve.a₄
  swap
  · exact hTateStep starCurve h₄ .importedTypeIIIStar ⟨hFourthStep, hA4Dvd2⟩
  have hFourthOrders : HasCoefficientOrders2 starCurve 1 2 3 4 5 :=
    ⟨hFourthStep.1, hFourthStep.2.1, hFourthStep.2.2.1, hA4Dvd2, hFourthStep.2.2.2.2⟩
  by_cases hA6Dvd3 : (p : ℤ_[p]) ^ 6 ∣ starCurve.a₆
  swap
  · exact hTateStep starCurve h₄ .importedTypeIIStar ⟨hFourthOrders, hA6Dvd3⟩
  exact ⟨starCurve, h₄, Or.inr ⟨hFourthStep.1, hFourthStep.2.1, hFourthStep.2.2.1, hA4Dvd2, hA6Dvd3⟩⟩

end ArithmeticResults.ConductorCount2
