/- Reading edition
Bounds translation parameters under specified coefficient orders and transfers the deeper
Tate divisibility tests for b6, a4 and a6 across integral changes.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

variable {R : Type*} [CommRing R] [IsDomain R] {π : R}

private theorem change_parameter_orders_of_12234 (hπ : Prime π) {a₁ a₂ a₃ a₄ a₆ r s t : R} (h₁ : π ∣ a₁)
    (h₂ : π ^ 2 ∣ a₂) (h₃ : π ^ 2 ∣ a₃) (h₄ : π ^ 3 ∣ a₄) (h₆ : π ^ 4 ∣ a₆)
    (h₁' : π ∣ a₁ + 2 * s) (h₂' : π ^ 2 ∣ a₂ - s * a₁ + 3 * r - s ^ 2)
    (h₃' : π ^ 2 ∣ a₃ + r * a₁ + 2 * t)
    (hFourCoeffDvd : π ^ 3 ∣ a₄ - s * a₃ + 2 * r * a₂ - (t + r * s) * a₁ + 3 * r ^ 2 - 2 * s * t)
    (hSixCoeffDvd : π ^ 4 ∣ a₆ + r * a₄ + r ^ 2 * a₂ + r ^ 3 - t * a₃ - t ^ 2 - r * t * a₁) :
    π ∣ s ∧ π ^ 2 ∣ r ∧ π ^ 2 ∣ t := by
  have hπ₀ := hπ.ne_zero
  obtain ⟨α₁, rfl⟩ := h₁
  obtain ⟨α₂, rfl⟩ := h₂
  obtain ⟨α₃, rfl⟩ := h₃
  obtain ⟨hWitness28, rfl⟩ := h₄
  obtain ⟨hCoeff4_2, rfl⟩ := h₆
  obtain ⟨β₁, e₁⟩ := h₁'
  obtain ⟨β₂, e₂⟩ := (dvd_pow_self π two_ne_zero).trans h₂'
  obtain ⟨β₃, e₃⟩ := (dvd_pow_self π two_ne_zero).trans h₃'
  obtain ⟨hQuot4, e₄⟩ := (dvd_pow_self π three_ne_zero).trans hFourCoeffDvd
  obtain ⟨hCoeff6_2, e₆⟩ := hSixCoeffDvd
  have hr : π ∣ r := hπ.dvd_of_dvd_pow (n := 3) ⟨4 * (π ^ 3 * hCoeff6_2 - π ^ 3 * hCoeff4_2 - r * π ^ 2 * hWitness28 -
      r ^ 2 * π * α₂ + t * π * α₃ + r * t * α₁) + π * (β₃ - π * α₃ - r * α₁) ^ 2 -
      r * (hQuot4 - π ^ 2 * hWitness28 + s * π * α₃ - 2 * r * π * α₂ + (t + r * s) * α₁) -
      r * t * (β₁ - α₁), by
    linear_combination 4 * e₆ + (2 * t + π * (β₃ - π * α₃ - r * α₁)) * e₃ - r * e₄ -
      r * t * e₁⟩
  obtain ⟨ρ, rfl⟩ := hr
  have hs : π ∣ s := hπ.dvd_of_dvd_pow (n := 2)
    ⟨π * α₂ - s * α₁ + 3 * ρ - β₂, by linear_combination -e₂⟩
  have ht : π ∣ t := hπ.dvd_of_dvd_pow (n := 2)
    ⟨π ^ 2 * ρ ^ 3 - π ^ 3 * hCoeff6_2 + π ^ 3 * hCoeff4_2 + π ^ 3 * ρ * hWitness28 + π ^ 3 * ρ ^ 2 * α₂ -
      π * t * α₃ - π * ρ * t * α₁, by linear_combination -e₆⟩
  obtain ⟨τ, rfl⟩ := ht
  have hτ : π ∣ τ := hπ.dvd_of_dvd_pow (n := 2) ⟨ρ ^ 3 - τ * α₃ - ρ * τ * α₁ +
      π * (hCoeff4_2 + ρ * hWitness28 + ρ ^ 2 * α₂ - hCoeff6_2),
    mul_left_cancel₀ (pow_ne_zero 2 hπ₀) (by linear_combination -e₆)⟩
  obtain ⟨τ, rfl⟩ := hτ
  have hρ : π ∣ ρ := hπ.dvd_of_dvd_pow (n := 3) ⟨hCoeff6_2 - hCoeff4_2 - ρ * hWitness28 - ρ ^ 2 * α₂ + τ * α₃ +
      τ ^ 2 + ρ * τ * α₁,
    mul_left_cancel₀ (pow_ne_zero 3 hπ₀) (by linear_combination e₆)⟩
  obtain ⟨ρ, rfl⟩ := hρ
  exact ⟨hs, ⟨ρ, by ring⟩, ⟨τ, by ring⟩⟩

private theorem cube_dvd_t_of_a6_order_five (hπ : Prime π) {a₁ a₂ a₃ a₄ a₆ r t : R}
    (h₁ : π ∣ a₁) (h₂ : π ^ 2 ∣ a₂) (h₃ : π ^ 3 ∣ a₃) (h₄ : π ^ 3 ∣ a₄) (h₆ : π ^ 5 ∣ a₆)
    (hr : π ^ 2 ∣ r) (ht : π ^ 2 ∣ t)
    (hSixCoeffDvd : π ^ 5 ∣ a₆ + r * a₄ + r ^ 2 * a₂ + r ^ 3 - t * a₃ - t ^ 2 - r * t * a₁) :
    π ^ 3 ∣ t := by
  obtain ⟨α₁, rfl⟩ := h₁
  obtain ⟨α₂, rfl⟩ := h₂
  obtain ⟨α₃, rfl⟩ := h₃
  obtain ⟨hWitness28, rfl⟩ := h₄
  obtain ⟨hCoeff4_2, rfl⟩ := h₆
  obtain ⟨ρ, rfl⟩ := hr
  obtain ⟨τ, rfl⟩ := ht
  obtain ⟨β, e⟩ := hSixCoeffDvd
  have hτ : π ∣ τ := hπ.dvd_of_dvd_pow (n := 2) ⟨hCoeff4_2 + ρ * hWitness28 + π * ρ ^ 2 * α₂ + π * ρ ^ 3 -
      τ * α₃ - ρ * τ * α₁ - β,
    mul_left_cancel₀ (pow_ne_zero 4 hπ.ne_zero) (by linear_combination -e)⟩
  obtain ⟨τ, rfl⟩ := hτ
  exact ⟨τ, by ring⟩

private theorem HasCoefficientOrders2.mono {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ jSix4 : ℕ} (h : HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆)
    (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃) (h₄ : j₄ ≤ i₄) (h₆ : jSix4 ≤ i₆) :
    HasCoefficientOrders2 W j₁ j₂ j₃ j₄ jSix4 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem padic_change_orders_of_12234 {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}
    {r s t : ℤ_[p]} (hW : HasCoefficientOrders2 W 1 2 2 3 4)
    (hW' : HasCoefficientOrders2 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 2 2 3 4) :
    (p : ℤ_[p]) ∣ s ∧ (p : ℤ_[p]) ^ 2 ∣ r ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  simp only [HasCoefficientOrders2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul,
    pow_one] at hW hW'
  exact change_parameter_orders_of_12234 PadicInt.prime_p hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2 hW'.1
    hW'.2.1 hW'.2.2.1 hW'.2.2.2.1 hW'.2.2.2.2

theorem deep_tate_tests_preserved : LateAdditiveTestPreservation := by
  rintro p _ W W' ⟨r, s, t, rfl⟩
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  refine ⟨fun hW hW' hb ↦ ?_, fun hW hW' ha ↦ ?_, fun hW hW' ha ↦ ?_⟩
  · obtain ⟨-, ⟨ρ, rfl⟩, -⟩ := padic_change_orders_of_12234 hW hW'
    obtain ⟨α₁, ha₁⟩ := hW.1
    obtain ⟨α₂, ha₂⟩ := hW.2.1
    obtain ⟨α₃, ha₃⟩ := hW.2.2.1
    obtain ⟨hWitness28, a4Quot⟩ := hW.2.2.2.1
    obtain ⟨β, hβ⟩ := hb
    simp only [variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul, b₂, b₄]
    refine ⟨β + 2 * ρ * (2 * hWitness28 + α₁ * α₃) + p * ρ ^ 2 * (α₁ ^ 2 + 4 * α₂) + 4 * p * ρ ^ 3, ?_⟩
    rw [hβ, ha₁, ha₂, ha₃, a4Quot]
    ring
  · obtain ⟨⟨σ, rfl⟩, ⟨ρ, rfl⟩, ht⟩ := padic_change_orders_of_12234
      (hW.mono le_rfl le_rfl (by norm_num) le_rfl (by norm_num))
      (hW'.mono le_rfl le_rfl (by norm_num) le_rfl (by norm_num))
    simp only [HasCoefficientOrders2, variableChange_a₄, variableChange_a₆, inv_one, Units.val_one,
      one_pow, one_mul, pow_one] at hW hW' ⊢
    obtain ⟨τ, rfl⟩ := cube_dvd_t_of_a6_order_five hp hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2
      (dvd_mul_right _ _) ht hW'.2.2.2.2
    obtain ⟨α₁, ha₁⟩ := hW.1
    obtain ⟨α₂, ha₂⟩ := hW.2.1
    obtain ⟨α₃, ha₃⟩ := hW.2.2.1
    obtain ⟨γ, hγ⟩ := ha
    refine ⟨γ - σ * α₃ + 2 * ρ * α₂ - (τ + ρ * σ) * α₁ + 3 * ρ ^ 2 - 2 * σ * τ, ?_⟩
    rw [hγ, ha₁, ha₂, ha₃]
    ring
  · obtain ⟨-, ⟨ρ, rfl⟩, ht⟩ := padic_change_orders_of_12234
      (hW.mono le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num))
      (hW'.mono le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num))
    simp only [HasCoefficientOrders2, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul,
      pow_one] at hW hW' ⊢
    obtain ⟨τ, rfl⟩ := cube_dvd_t_of_a6_order_five hp hW.1 hW.2.1 hW.2.2.1
      ((pow_dvd_pow _ (by norm_num)).trans hW.2.2.2.1) hW.2.2.2.2 (dvd_mul_right _ _) ht
      hW'.2.2.2.2
    obtain ⟨α₁, ha₁⟩ := hW.1
    obtain ⟨α₂, ha₂⟩ := hW.2.1
    obtain ⟨α₃, ha₃⟩ := hW.2.2.1
    obtain ⟨hWitness28, a4Quot⟩ := hW.2.2.2.1
    obtain ⟨γ, hγ⟩ := ha
    refine ⟨γ + ρ * hWitness28 + ρ ^ 2 * α₂ + ρ ^ 3 - τ * α₃ - τ ^ 2 - ρ * τ * α₁, ?_⟩
    rw [hγ, ha₁, ha₂, ha₃, a4Quot]
    ring

end ArithmeticResults.ConductorCount2
