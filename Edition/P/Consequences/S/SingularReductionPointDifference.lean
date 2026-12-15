/- Reading edition
Combines divisibility of coordinates of points reducing to the singular point with a
square from cube divisibility lemma to control differences of two such points.
-/

module
public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open ConductorCount2 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma sq_dvd_of_dvd_and_cube_dvd_sq {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a)
    (h : (p : ℤ_[p]) ^ 3 ∣ a ^ 2) : (p : ℤ_[p]) ^ 2 ∣ a := by
  obtain ⟨b, rfl⟩ := ha
  have hp : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  have hb : (p : ℤ_[p]) ∣ b ^ 2 := by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, mul_left_cancel₀ (pow_ne_zero 2 hp) (by linear_combination hc)⟩
  obtain ⟨c, rfl⟩ := PadicInt.prime_p.dvd_of_dvd_pow hb
  exact ⟨c, by ring⟩

theorem singular_point_difference_bound : ShiftedCriterionOfStarCoordinates := by
  intro hDepthOne p _ W n hn hW x₁ y₁ x₂ y₂ h₁ h₂ hx₁ hx₂
  have hy₁ := (hDepthOne p W n hn hW x₁ y₁ h₁).1
  have hy₂ := (hDepthOne p W n hn hW x₂ y₂ h₂).1
  obtain ⟨⟨ha₁, ha₂, ha₃, haFour, -⟩, hNotDvdA⟩ := hW
  rw [pow_one] at ha₁ ha₂
  refine ⟨2, ?_, fun hN ↦ hNotDvdA (sq_dvd_of_dvd_and_cube_dvd_sq ha₂ ?_)⟩
  · refine dvd_add (dvd_add (dvd_add hy₁ hy₂) ?_) ((pow_dvd_pow _ (by omega)).trans ha₃)
    exact sq (p : ℤ_[p]) ▸ mul_dvd_mul ha₁ h₁.2.1
  · have hN' : (p : ℤ_[p]) ^ 3 ∣ x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ -
        W.a₁ * y₂ - W.a₂ ^ 2 := by
      obtain ⟨a, ha⟩ := ha₁
      obtain ⟨b, hb⟩ := ha₂
      obtain ⟨d, hd⟩ := (pow_dvd_pow _ (by omega : 3 ≤ (n + 5) / 2)).trans haFour
      obtain ⟨e₁, he₁⟩ := hx₁
      obtain ⟨e₂, he₂⟩ := hx₂
      obtain ⟨f, rfl⟩ := hy₂
      obtain rfl := eq_sub_of_add_eq he₁
      obtain rfl := eq_sub_of_add_eq he₂
      refine ⟨p * e₁ ^ 2 + p * e₁ * e₂ + p * e₂ ^ 2 - 2 * b * (e₁ + e₂) + d - a * f, ?_⟩
      rw [ha, hb, hd]
      ring
    simpa using dvd_sub hN hN'

end ArithmeticResults
