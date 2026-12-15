/- Reading edition
Derives divisibility of translation parameters for changes preserving a cusp at the origin
and transfers successive divisibility tests for a6, b8 and b6.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

section Translate

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (r s t : R)

private lemma a6_of_unit_scale_change : ((⟨1, r, s, t⟩ : VariableChange R) • W).a₆ =
    W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
  simp only [variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]

private lemma b6_of_unit_scale_change : ((⟨1, r, s, t⟩ : VariableChange R) • W).b₆ =
    W.b₆ + 2 * r * W.b₄ + r ^ 2 * W.b₂ + 4 * r ^ 3 := by
  simp only [variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul]

private lemma b8_of_unit_scale_change : ((⟨1, r, s, t⟩ : VariableChange R) • W).b₈ =
    W.b₈ + 3 * r * W.b₆ + 3 * r ^ 2 * W.b₄ + r ^ 3 * W.b₂ + 3 * r ^ 4 := by
  simp only [variableChange_b₈, inv_one, Units.val_one, one_pow, one_mul]

end Translate

variable {p : ℕ} [Fact p.Prime]

private lemma dvd_b4_b6_b8_of_cusp {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin2 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, -⟩ := h
  refine ⟨⟨W.a₁ * a + 2 * b, ?_⟩, ⟨p * a ^ 2 + 4 * c, ?_⟩,
    ⟨W.a₁ ^ 2 * c + 4 * W.a₂ * c - W.a₁ * p * a * b + W.a₂ * p * a ^ 2 - p * b ^ 2, ?_⟩⟩ <;>
    simp only [b₄, b₆, b₈, ha, hb, hc] <;> ring

private lemma dvd_r_t_of_cusp_change {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]} (hW : HasCuspAtOrigin2 W)
    (hW' : HasCuspAtOrigin2 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W)) :
    (p : ℤ_[p]) ∣ r ∧ (p : ℤ_[p]) ∣ t := by
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨hFourB, hSmall, hbEightDvd⟩ := dvd_b4_b6_b8_of_cusp hW
  obtain ⟨-, hbSixPrimeDvd, hbEightPrimeDvd⟩ := dvd_b4_b6_b8_of_cusp hW'
  rw [b6_of_unit_scale_change] at hbSixPrimeDvd
  rw [b8_of_unit_scale_change] at hbEightPrimeDvd
  have h2 := hW.2.2.2
  have hbSixDvd := (dvd_add_right ((hSmall.add (hFourB.mul_left _)).add (h2.mul_left _))).mp hbSixPrimeDvd
  have hbEightDvd2 := (dvd_add_right
    (((hbEightDvd.add (hSmall.mul_left _)).add (hFourB.mul_left _)).add (h2.mul_left _))).mp hbEightPrimeDvd
  have hr : (p : ℤ_[p]) ∣ r := by
    refine hp.dvd_of_dvd_pow (n := 4) ?_
    rw [show r ^ 4 = r * (4 * r ^ 3) - 3 * r ^ 4 by ring]
    exact (hbSixDvd.mul_left r).sub hbEightDvd2
  refine ⟨hr, hp.dvd_of_dvd_pow (n := 2) ?_⟩
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩, -⟩ := hW
  obtain ⟨ρ, rfl⟩ := hr
  obtain ⟨δ, hδ⟩ := hW'.2.2.1
  rw [a6_of_unit_scale_change] at hδ
  exact ⟨γ + p * ρ * β + p * ρ ^ 2 * W.a₂ + p ^ 2 * ρ ^ 3 - t * α - ρ * t * W.a₁ - δ, by
    linear_combination -hδ + hγ + p * ρ * hβ - t * hα⟩

theorem cusp_divisibility_tests_preserved : CuspTestPreservation := by
  rintro p _ W W' ⟨r, s, t, rfl⟩ hW hW'
  obtain ⟨⟨ρ, rfl⟩, ⟨τ, rfl⟩⟩ := dvd_r_t_of_cusp_change hW hW'
  obtain ⟨⟨δ, hδ⟩, -, -⟩ := dvd_b4_b6_b8_of_cusp hW
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, -, ⟨ε, hε⟩⟩ := hW
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨γ, hγ⟩ ⟨η, hη⟩ ↦ ?_, fun ⟨γ, hγ⟩ ⟨η, hη⟩ ⟨θ, hθ⟩ ↦ ?_⟩
  · rw [a6_of_unit_scale_change]
    exact ⟨γ + ρ * β + ρ ^ 2 * W.a₂ + p * ρ ^ 3 - τ * α - τ ^ 2 - ρ * τ * W.a₁, by
      linear_combination hγ + p * ρ * hβ - p * τ * hα⟩
  · rw [b8_of_unit_scale_change, b₆]
    exact ⟨η + 3 * ρ * (α ^ 2 + 4 * γ) + 3 * ρ ^ 2 * δ + p * ρ ^ 3 * ε + 3 * p * ρ ^ 4, by
      linear_combination hη + 3 * p * ρ * ((W.a₃ + p * α) * hα + 4 * hγ) +
        3 * p ^ 2 * ρ ^ 2 * hδ + p ^ 3 * ρ ^ 3 * hε⟩
  · obtain ⟨κ, rfl⟩ : (p : ℤ_[p]) ∣ δ := by
      refine PadicInt.prime_p.dvd_of_dvd_pow (n := 2) ⟨p * ε * θ - 4 * η, ?_⟩
      refine mul_left_cancel₀ (pow_ne_zero 2 PadicInt.prime_p.ne_zero) ?_
      linear_combination W.b_relation - 4 * hη + W.b₂ * hθ + p ^ 3 * θ * hε -
        (W.b₄ + p * δ) * hδ
    rw [b6_of_unit_scale_change]
    exact ⟨θ + 2 * ρ * κ + ρ ^ 2 * ε + 4 * ρ ^ 3, by
      linear_combination hθ + 2 * p * ρ * hδ + p ^ 2 * ρ ^ 2 * hε⟩

end ArithmeticResults.ConductorCount2
