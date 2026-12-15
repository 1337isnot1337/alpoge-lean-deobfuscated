/- Reading edition
Uses invariance under unit scaling and rigidity under strict changes to show that Tate
models of the same p-adic curve agree in Kodaira symbol and discriminant valuation.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private noncomputable def unitScaling (w : ℤ_[p]ˣ) : VariableChange ℤ_[p] := ⟨w⁻¹, 0, 0, 0⟩

private theorem tate_form_unit_scaling (W : WeierstrassCurve ℤ_[p]) (w : ℤ_[p]ˣ) (κ : KodairaSymbol2)
    (h : IsTateForm2 W κ) : IsTateForm2 (unitScaling w • W) κ := by
  have hd : cubicDisc2 (unitScaling w • W) = (w : ℤ_[p]) ^ 12 * cubicDisc2 W := by
    simp only [cubicDisc2, unitScaling, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  have hq : (unitScaling w • W).a₄ ^ 2 - 4 * (unitScaling w • W).a₂ * (unitScaling w • W).a₆ =
      (w : ℤ_[p]) ^ 8 * (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [unitScaling, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  rcases κ with n | _ | _ | _ | _ | n | _ | _ | _ <;>
  simp_all [IsTateForm2, HasCoefficientOrders2, HasCuspAtOrigin2, HasStarOrders2, SatisfiesStarCondition2,
    unitScaling, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_b₂, variableChange_b₆, variableChange_b₈,
    variableChange_c₄, variableChange_Δ]


private theorem tate_invariants_eq_of_norm_le_one (hT : StrictChangeTateRigidity)
    {W W' : WeierstrassCurve ℤ_[p]} {κ κ' : KodairaSymbol2} (D : VariableChange ℚ_[p])
    (hD : D • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]) (hu : ‖(D.u : ℚ_[p])‖ ≤ 1)
    (hΔ : W'.Δ ≠ 0) (hW : IsTateForm2 W κ) (hW' : IsTateForm2 W' κ') :
    κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation := by
  set v : ℤ_[p] := ⟨D.u, hu⟩ with hWitness
  have hValEq3 : (v : ℚ_[p]) = D.u := rfl
  set W'' : WeierstrassCurve ℤ_[p] :=
    ⟨v * W'.a₁, v ^ 2 * W'.a₂, v ^ 3 * W'.a₃, v ^ 4 * W'.a₄, v ^ 6 * W'.a₆⟩ with hNextScale
  set S : VariableChange ℚ_[p] := ⟨D.u⁻¹, 0, 0, 0⟩ with hS
  have hSumHeight : (S * D) • W.baseChange ℚ_[p] = W''.baseChange ℚ_[p] := by
    rw [mul_smul, hD]
    ext <;> simp [hS, hNextScale, hValEq3, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
  have hMapUnit : algebraMap ℤ_[p] ℚ_[p] ((1 : ℤ_[p]ˣ) : ℤ_[p]) = (S * D).u := by
    simp [hS, VariableChange.mul_def]
  have : IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := ⟨⟨W, rfl⟩⟩
  have : IsIntegral ℤ_[p] (W''.baseChange ℚ_[p]) := ⟨⟨W'', rfl⟩⟩
  obtain ⟨r, hr⟩ := r_integral_of_u_integral hSumHeight hMapUnit
  obtain ⟨s, hs⟩ := s_integral_of_u_integral hSumHeight hMapUnit
  obtain ⟨t, ht⟩ := t_integral_of_u_integral hSumHeight hMapUnit
  have hCAux5 : W'' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W := by
    refine WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) ?_
    beta_reduce
    rw [← map_variableChange]
    refine hSumHeight.symm.trans ?_
    congr 1
    ext
    · rw [← hMapUnit]
      simp [VariableChange.map]
    all_goals simp [VariableChange.map, hr, hs, ht]
  have hTRpow : IsStrictChange W W'' := ⟨r, s, t, hCAux5⟩
  have hDeltaMap2 : W.Δ = W''.Δ := by simp [hCAux5, variableChange_Δ]
  by_cases hp : (p : ℤ_[p]) ∣ v
  · refine absurd ?_ (hT p W W'' κ hTRpow hW).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hNextScale]
    · simpa using hp.mul_right W'.a₁
    all_goals exact (pow_dvd_pow_of_dvd hp _).mul_right _
  · obtain ⟨w, hw⟩ : IsUnit v :=
      PadicInt.isUnit_iff.mpr (le_antisymm v.norm_le_one
        (not_lt.mp fun h => hp ((PadicInt.norm_lt_one_iff_dvd v).mp h)))
    have hFourK : W'' = unitScaling w • W' := by
      ext <;> simp [unitScaling, hNextScale, hw, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, variableChange_a₆]
    refine ⟨(hT p W W'' κ hTRpow hW).1 κ' (hFourK ▸ tate_form_unit_scaling W' w κ' hW'), ?_⟩
    have hw0 : (w : ℤ_[p]).valuation = 0 := by
      have h := PadicInt.valuation_mul w.ne_zero w⁻¹.ne_zero
      rw [Units.mul_inv, PadicInt.valuation_one] at h
      omega
    rw [hDeltaMap2, hFourK, variableChange_Δ]
    simp only [unitScaling, inv_inv]
    rw [PadicInt.valuation_mul (pow_ne_zero _ w.ne_zero) hΔ, PadicInt.valuation_pow, hw0]
    simp

theorem tate_uniqueness_from_rigidity : TateUniquenessFromRigidity := by
  intro hT p _ E hE W W' κ κ' ⟨C, hC⟩ ⟨C', hC'⟩ hW hW'
  have hD : (C' * C⁻¹) • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p] := by
    rw [← hC, mul_smul, inv_smul_smul, hC']
  have hΔ : ∀ {V : WeierstrassCurve ℤ_[p]} {B : VariableChange ℚ_[p]},
      B • E = V.baseChange ℚ_[p] → V.Δ ≠ 0 := by
    intro V B hB h0
    have h := congr_arg WeierstrassCurve.Δ hB
    simp [WeierstrassCurve.baseChange, variableChange_Δ, map_Δ, h0, hE] at h
  set D := C' * C⁻¹ with hDTerm
  rcases le_or_gt ‖(D.u : ℚ_[p])‖ 1 with hu | hu
  · exact tate_invariants_eq_of_norm_le_one hT D hD hu (hΔ hC') hW hW'
  · have hu' : ‖(D⁻¹.u : ℚ_[p])‖ ≤ 1 := by
      change ‖((D.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_le_one_of_one_le₀ hu.le
    have h := tate_invariants_eq_of_norm_le_one hT D⁻¹ (by rw [← hD, inv_smul_smul]) hu' (hΔ hC) hW' hW
    exact ⟨h.1.symm, h.2.symm⟩

end ArithmeticResults.ConductorCount2
