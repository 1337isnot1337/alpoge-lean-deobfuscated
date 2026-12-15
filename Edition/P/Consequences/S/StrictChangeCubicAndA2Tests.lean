/- Reading edition
Derives divisibility constraints on strict coordinate changes and proves preservation of
the p⁷ cubic discriminant test and p² divisibility of a2 at their respective reduction
stages.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve PadicInt

variable {p : ℕ} [Fact p.Prime]

private def monicCubicDisc {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

private lemma toZMod_eq_zero_iff_dvd {x : ℤ_[p]} : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma toZMod_prime_eq_zero : toZMod (p : ℤ_[p]) = 0 := toZMod_eq_zero_iff_dvd.2 dvd_rfl

private lemma dvd_of_pow_mul_eq_succ_pow_mul {u v : ℤ_[p]} (k : ℕ)
    (h : (p : ℤ_[p]) ^ k * u = (p : ℤ_[p]) ^ (k + 1) * v) : (p : ℤ_[p]) ∣ u := by
  refine ⟨v, mul_left_cancel₀ (pow_ne_zero k ?_) (by rw [h]; ring)⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

private lemma monic_cubic_disc_congr_mod_prime {a b c a' b' c' : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a - a')
    (hb : (p : ℤ_[p]) ∣ b - b') (hc : (p : ℤ_[p]) ∣ c - c') :
    (p : ℤ_[p]) ∣ monicCubicDisc a b c - monicCubicDisc a' b' c' := by
  rw [← toZMod_eq_zero_iff_dvd, map_sub] at ha hb hc ⊢
  rw [sub_eq_zero] at ha hb hc ⊢
  simp only [monicCubicDisc, map_sub, map_add, map_mul, map_pow, map_ofNat, ha, hb, hc]

private lemma strict_change_coefficients (W : WeierstrassCurve ℤ_[p]) (r s t : ℤ_[p]) :
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₁ = W.a₁ + 2 * s ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2 ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₃ = W.a₃ + r * W.a₁ + 2 * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₄ =
      W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₆ =
      W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, and_self]

private lemma strict_change_parameter_orders {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders2 W 1 1 2 2 3)
    (hW' : HasCoefficientOrders2 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3) :
    (p : ℤ_[p]) ∣ r ∧ (p : ℤ_[p]) ∣ s ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := strict_change_coefficients W r s t
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, hAThree2⟩, ⟨A₄, hAFour3⟩, ⟨derivValues, hASix⟩⟩ := hW
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, hBoundG⟩, ⟨B₄, hB4_3⟩, ⟨tBadSet, hBadSet⟩⟩ := hW'
  rw [h₁, hA₁] at hB₁
  rw [h₂, hA₁, hA₂] at hB₂
  rw [h₃, hA₁, hAThree2] at hBoundG
  rw [h₄, hA₁, hA₂, hAThree2, hAFour3] at hB4_3
  rw [h₆, hA₁, hA₂, hAThree2, hAFour3, hASix] at hBadSet
  have e₁ := congrArg toZMod hB₁
  have e₃ := congrArg toZMod hBoundG
  have e₄ := congrArg toZMod hB4_3
  have e₆ := congrArg toZMod hBadSet
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_prime_eq_zero] at e₁ e₃ e₄ e₆
  have hr : (p : ℤ_[p]) ∣ r := by
    rw [← toZMod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 4) (by norm_num)]
    linear_combination (3 * toZMod r ^ 2 + 2 * toZMod s * toZMod t) * e₄ +
      2 * toZMod s * toZMod t ^ 2 * e₁ - 8 * toZMod r * e₆ - 4 * toZMod r * toZMod t * e₃
  obtain ⟨x, rfl⟩ := hr
  have e₂ := congrArg toZMod hB₂
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_prime_eq_zero] at e₂ e₆
  have hs : (p : ℤ_[p]) ∣ s := by
    rw [← toZMod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₂
  have ht : (p : ℤ_[p]) ∣ t := by
    rw [← toZMod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₆
  obtain ⟨z, rfl⟩ := ht
  have hz : (p : ℤ_[p]) ∣ z ^ 2 := dvd_of_pow_mul_eq_succ_pow_mul 2
    (v := derivValues + x * A₄ + x ^ 2 * A₂ + x ^ 3 - z * A₃ - x * z * A₁ - tBadSet) (by linear_combination -hBadSet)
  rw [← toZMod_eq_zero_iff_dvd, map_pow, pow_eq_zero_iff two_ne_zero,
    toZMod_eq_zero_iff_dvd] at hz
  exact ⟨dvd_mul_right _ _, hs, by rw [pow_two]; exact mul_dvd_mul_left _ hz⟩

private lemma strict_change_preserves_cubic_test {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders2 W 1 1 2 2 3)
    (hW' : HasCoefficientOrders2 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3)
    (h : (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 W) :
    (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) := by
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := strict_change_parameter_orders hW hW'
  obtain ⟨_, h₂, _, h₄, h₆⟩ := strict_change_coefficients W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, hAThree2⟩, ⟨A₄, hAFour3⟩, ⟨derivValues, hASix⟩⟩ := hW
  set π : ℤ_[p] := (p : ℤ_[p])
  have hD : cubicDisc2 W = π ^ 6 * monicCubicDisc A₂ A₄ derivValues := by
    rw [cubicDisc2, monicCubicDisc, hA₂, hAFour3, hASix]
    ring
  have hD' : cubicDisc2 ((⟨1, π * x, π * y, π ^ 2 * z⟩ : VariableChange ℤ_[p]) • W) =
      π ^ 6 * monicCubicDisc (A₂ + 3 * x + π * (-(y * A₁) - y ^ 2))
        (A₄ + 2 * x * A₂ + 3 * x ^ 2 + π * (-(y * A₃) - (z + x * y) * A₁ - 2 * y * z))
        (derivValues + x * A₄ + x ^ 2 * A₂ + x ^ 3 + π * (-(z * A₃) - z ^ 2 - x * z * A₁)) := by
    rw [cubicDisc2, monicCubicDisc, h₂, h₄, h₆, hA₁, hA₂, hAThree2, hAFour3, hASix]
    ring
  have hT : monicCubicDisc (A₂ + 3 * x) (A₄ + 2 * x * A₂ + 3 * x ^ 2)
      (derivValues + x * A₄ + x ^ 2 * A₂ + x ^ 3) = monicCubicDisc A₂ A₄ derivValues := by
    simp only [monicCubicDisc]
    ring
  have hp : (p : ℤ_[p]) ^ 6 ≠ 0 := pow_ne_zero 6 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [hD, pow_succ, mul_dvd_mul_iff_left hp] at h
  rw [hD', pow_succ]
  refine mul_dvd_mul_left _ ?_
  rw [← hT] at h
  refine (dvd_sub_left h).1 (monic_cubic_disc_congr_mod_prime ?_ ?_ ?_) <;>
    exact ⟨_, add_sub_cancel_left _ _⟩

private lemma strict_change_preserves_a2_test {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders2 W 1 1 2 3 4)
    (hW' : HasCoefficientOrders2 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 3 4)
    (h : (p : ℤ_[p]) ^ 2 ∣ W.a₂) :
    (p : ℤ_[p]) ^ 2 ∣ ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ := by
  have weaken {V : WeierstrassCurve ℤ_[p]} (hV : HasCoefficientOrders2 V 1 1 2 3 4) :
      HasCoefficientOrders2 V 1 1 2 2 3 :=
    ⟨hV.1, hV.2.1, hV.2.2.1, (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.1,
      (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.2⟩
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := strict_change_parameter_orders (weaken hW) (weaken hW')
  obtain ⟨_, h₂, _, h₄, h₆⟩ := strict_change_coefficients W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, hAThree2⟩, ⟨A₄, hAFour3⟩, ⟨derivValues, hASix⟩⟩ := hW
  obtain ⟨-, -, -, ⟨B₄, hB4_3⟩, ⟨tBadSet, hBadSet⟩⟩ := hW'
  rw [h₄, hA₁, hA₂, hAThree2, hAFour3] at hB4_3
  rw [h₆, hA₁, hA₂, hAThree2, hAFour3, hASix] at hBadSet
  have e₄ := dvd_of_pow_mul_eq_succ_pow_mul 2 (u := 2 * x * A₂ + 3 * x ^ 2)
    (v := B₄ - A₄ + y * A₃ + (z + x * y) * A₁ + 2 * y * z) (by linear_combination hB4_3)
  have e₆ := dvd_of_pow_mul_eq_succ_pow_mul 3 (u := x ^ 2 * A₂ + x ^ 3)
    (v := tBadSet - derivValues - x * A₄ + z * A₃ + z ^ 2 + x * z * A₁) (by linear_combination hBadSet)
  rw [← toZMod_eq_zero_iff_dvd] at e₄ e₆
  simp only [map_add, map_mul, map_pow, map_ofNat] at e₄ e₆
  have hx : (p : ℤ_[p]) ∣ x := by
    rw [← toZMod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 3) (by norm_num)]
    linear_combination toZMod x * e₄ - 2 * e₆
  obtain ⟨w, rfl⟩ := hx
  rw [h₂, hA₁, show ∀ a : ℤ_[p], a - p * y * (p ^ 1 * A₁) + 3 * (p * (p * w)) - (p * y) ^ 2 =
    a + p ^ 2 * (3 * w - y * A₁ - y ^ 2) from fun _ => by ring]
  exact dvd_add h (dvd_mul_right _ _)

theorem cubic_disc_and_a2_preservation : CubicDiscAndA2Preservation := by
  intro p _ W W' ⟨r, s, t, hW'⟩
  subst hW'
  exact ⟨strict_change_preserves_cubic_test, strict_change_preserves_a2_test⟩

end ArithmeticResults.ConductorCount2
