/- Reading edition
Shows that rational variable changes preserve the conductor by commuting with p-adic base
change and preserving integral model sets and local Ogg values.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem is_model_of_change_iff (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (E : WeierstrassCurve ℚ_[p]) : IsModelOf2 W (C • E) ↔ IsModelOf2 W E := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D * C, by rw [mul_smul, hD]⟩
  · rintro ⟨D, hD⟩
    exact ⟨D * C⁻¹, by rw [mul_smul, inv_smul_smul, hD]⟩

private theorem ogg_values_change_invariant (C : VariableChange ℚ_[p]) (E : WeierstrassCurve ℚ_[p]) :
    importedOggValues (C • E) = importedOggValues E := by
  ext f
  simp only [importedOggValues, Set.mem_ofPred_eq, is_model_of_change_iff]

private theorem base_change_variable_change (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    (C • E).baseChange ℚ_[p] = C.baseChange ℚ_[p] • E.baseChange ℚ_[p] :=
  (map_variableChange E C _).symm

theorem conductor_variable_change_invariant : ConductorVariableChangeInvariance := by
  intro C E
  unfold importedConductor importedConductorExponent
  refine finprod_congr fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [base_change_variable_change, ogg_values_change_invariant]

end ArithmeticResults.ConductorCount2
