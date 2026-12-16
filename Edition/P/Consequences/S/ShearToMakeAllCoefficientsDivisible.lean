/- Reading edition
Use a shear with parameter s and r = t = 0 to make all five coefficients divisible by p where
needed. For starred types the identity suffices. The change preserves each Tate form outside type I.
-/

module

public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem dvd_iff_toZMod_eq_zero (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem exists_shift_of_disc_zero (a₁ a₂ : ZMod p) (h : a₁ ^ 2 + 4 * a₂ = 0) :
    ∃ s : ZMod p, a₁ + 2 * s = 0 ∧ a₂ - s * a₁ - s ^ 2 = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨a₂, ?_⟩
    decide +revert
  · have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    refine ⟨-a₁ / 2, by field_simp; ring, ?_⟩
    field_simp
    linear_combination h

private theorem exists_shear_of_dvd_b_two (W : WeierstrassCurve ℤ_[p]) (hb : (p : ℤ_[p]) ∣ W.b₂) :
    ∃ s : ℤ_[p], (p : ℤ_[p]) ∣ W.a₁ + 2 * s ∧ (p : ℤ_[p]) ∣ W.a₂ - s * W.a₁ - s ^ 2 := by
  rw [dvd_iff_toZMod_eq_zero] at hb
  obtain ⟨σ, h₁, h₂⟩ := exists_shift_of_disc_zero (PadicInt.toZMod W.a₁) (PadicInt.toZMod W.a₂)
    (by simpa [b₂, map_ofNat] using hb)
  refine ⟨(σ.val : ℤ_[p]), ?_, ?_⟩ <;> simpa [dvd_iff_toZMod_eq_zero, map_ofNat]

private noncomputable def shearVariableChange (s : ℤ_[p]) : VariableChange ℤ_[p] := ⟨1, 0, s, 0⟩

section AuxiliaryResults4

variable (W : WeierstrassCurve ℤ_[p]) (s : ℤ_[p])

private theorem shear_a1 : (shearVariableChange s • W).a₁ = W.a₁ + 2 * s := by
  simp [shearVariableChange, variableChange_def]

private theorem shear_a2 : (shearVariableChange s • W).a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by
  simp [shearVariableChange, variableChange_def]

private theorem shear_a3 : (shearVariableChange s • W).a₃ = W.a₃ := by
  simp [shearVariableChange, variableChange_def]

private theorem shear_a4 : (shearVariableChange s • W).a₄ = W.a₄ - s * W.a₃ := by
  simp [shearVariableChange, variableChange_def]

private theorem shear_a6 : (shearVariableChange s • W).a₆ = W.a₆ := by
  simp [shearVariableChange, variableChange_def]

private theorem shear_b2 : (shearVariableChange s • W).b₂ = W.b₂ := by
  simp [shearVariableChange, variableChange_b₂]

private theorem shear_b6 : (shearVariableChange s • W).b₆ = W.b₆ := by
  simp [shearVariableChange, variableChange_b₆]

private theorem shear_b8 : (shearVariableChange s • W).b₈ = W.b₈ := by
  simp [shearVariableChange, variableChange_b₈]

private theorem shear_preserves_cusp_condition (h : HasCuspAtOrigin2 W) : HasCuspAtOrigin2 (shearVariableChange s • W) := by
  obtain ⟨h₃, h₄, h₆, hb⟩ := h
  rw [HasCuspAtOrigin2, shear_a3, shear_a4, shear_a6, shear_b2]
  exact ⟨h₃, dvd_sub h₄ (dvd_mul_of_dvd_right h₃ s), h₆, hb⟩

end AuxiliaryResults4

private theorem coefficientOrders_one_of_le {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ : ℕ}
    (h : HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆) (h₁ : 1 ≤ i₁) (h₂ : 1 ≤ i₂) (h₃ : 1 ≤ i₃)
    (h₄ : 1 ≤ i₄) (h₆ : 1 ≤ i₆) : HasCoefficientOrders2 W 1 1 1 1 1 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem exists_shear_all_divisible (W : WeierstrassCurve ℤ_[p])
    (h : HasCuspAtOrigin2 W) : ∃ s : ℤ_[p], HasCoefficientOrders2 (shearVariableChange s • W) 1 1 1 1 1 := by
  obtain ⟨s, h₁, h₂⟩ := exists_shear_of_dvd_b_two W h.2.2.2
  obtain ⟨h₃, h₄, h₆, -⟩ := shear_preserves_cusp_condition W s h
  refine ⟨s, ?_⟩
  simp only [HasCoefficientOrders2, pow_one, shear_a1, shear_a2]
  exact ⟨h₁, h₂, h₃, h₄, h₆⟩

theorem exists_variable_change_all_div_p : NonTypeINormalization := by
  intro p _ W κ hW hκ
  cases κ with
  | importedTypeI n => exact absurd rfl (hκ n)
  | importedTypeII | importedTypeIII | importedTypeIV =>
    obtain ⟨s, hs⟩ := exists_shear_all_divisible W hW.1
    refine ⟨shearVariableChange s, hs, ?_⟩
    simp only [IsTateForm2, shear_a6, shear_b6, shear_b8] at hW ⊢
    exact ⟨shear_preserves_cusp_condition W s hW.1, hW.2⟩
  | importedTypeIStar n =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    cases n with
    | zero => exact coefficientOrders_one_of_le hW.1 le_rfl le_rfl (by omega) (by omega) (by omega)
    | succ n =>
      exact coefficientOrders_one_of_le hW.1.1 le_rfl le_rfl (by omega) (by omega) (by omega)
  | importedTypeIVStar | importedTypeIIIStar | importedTypeIIStar =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    exact coefficientOrders_one_of_le hW.1 le_rfl (by omega) (by omega) (by omega) (by omega)

end ArithmeticResults
