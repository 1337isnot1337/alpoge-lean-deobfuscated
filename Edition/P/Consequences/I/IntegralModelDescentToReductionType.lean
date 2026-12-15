/- Reading edition
Uses descent on discriminant valuation and rescaling by a twelfth power of p to obtain an
integral model with a reduction type under the assumed classification step.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}

private lemma IsModelOf2.of_translation (hW : IsModelOf2 W E) (h : IsStrictChange W W') :
    IsModelOf2 W' E := by
  obtain ⟨C, hC⟩ := hW
  obtain ⟨r, s, t, rfl⟩ := h
  refine ⟨VariableChange.baseChange ⟨1, r, s, t⟩ ℚ_[p] * C, ?_⟩
  rw [mul_smul, hC]
  exact map_variableChange _ _ _

private lemma IsStrictChange.discriminant_eq (h : IsStrictChange W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma IsModelOf2.discriminant_ne_zero2 (hW : IsModelOf2 W E) (hE : E.Δ ≠ 0) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact hE (by simpa using h)

private lemma IsModelOf2.exists_model_disc_scaled_by_twelfth (hW : IsModelOf2 W E) (h : HasCoefficientOrders2 W 1 2 3 4 6) :
    ∃ W₁ : WeierstrassCurve ℤ_[p], IsModelOf2 W₁ E ∧ W.Δ = (p : ℤ_[p]) ^ 12 * W₁.Δ := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩ * C, ?_⟩, ?_⟩
  · rw [mul_smul, hC]
    ext <;> simp [variableChange_def, baseChange, h₁, h₂, h₃, h₄, h₆] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃, h₄, h₆]
    ring

private lemma exists_typed_model_by_disc_descent (hDistLe2 : TateFormOrScalable) (hE : E.Δ ≠ 0) (n : ℕ) :
    ∀ W : WeierstrassCurve ℤ_[p], W.Δ.valuation = n → IsModelOf2 W E →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), IsModelOf2 W' E ∧ IsTateForm2 W' κ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  obtain ⟨W', hT, ⟨κ, hκ⟩ | hNoReduction2⟩ := hDistLe2 p W (hW.discriminant_ne_zero2 hE)
  · exact ⟨W', κ, hW.of_translation hT, hκ⟩
  obtain ⟨W₁, hW₁, hΔ⟩ := (hW.of_translation hT).exists_model_disc_scaled_by_twelfth hNoReduction2
  have hΔ₁ : W₁.Δ ≠ 0 := hW₁.discriminant_ne_zero2 hE
  refine ih _ ?_ W₁ rfl hW₁
  rw [← hn, ← hT.discriminant_eq, hΔ, PadicInt.valuation_p_pow_mul _ _ hΔ₁]
  omega

theorem exists_typed_model_of_reduction_step : TateExistenceFromDichotomy := by
  intro hDistLe2 p _ E hE
  obtain ⟨C, hC⟩ := exists_isIntegral ℤ_[p] E
  exact exists_typed_model_by_disc_descent hDistLe2 hE _ (integralModel ℤ_[p] (C • E)) rfl
    ⟨C, (baseChange_integralModel_eq ℤ_[p] (C • E)).symm⟩

end ArithmeticResults.ConductorCount2
