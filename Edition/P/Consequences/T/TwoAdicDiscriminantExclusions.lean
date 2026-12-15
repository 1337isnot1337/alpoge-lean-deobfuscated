/- Reading edition
Uses congruences for a transformed cubic discriminant to exclude divisibility of Δ by 2⁹,
2¹¹ and 2¹⁵ for types II, IV and IV* respectively.
-/

module

public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

private theorem two_pow_dvd_iff_toZModPow_eq_zero (n : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]

private theorem two_dvd_iff_toZModPow_one_eq_zero (x : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZModPow 1 x = 0 := by
  rw [← two_pow_dvd_iff_toZModPow_eq_zero, pow_one]

private theorem two_adic_even_or_odd (x : ℤ_[2]) :
    ∃ k, x = 2 * k ∨ x = 2 * k + 1 := by
  have h : ∀ z : ZMod (2 ^ 1), z = 0 ∨ z = 1 := by decide
  rcases h (PadicInt.toZModPow 1 x) with h | h
  · obtain ⟨k, hk⟩ := (two_dvd_iff_toZModPow_one_eq_zero x).2 h
    exact ⟨k, .inl hk⟩
  · obtain ⟨k, hk⟩ :=
      (two_dvd_iff_toZModPow_one_eq_zero (x - 1)).2 (by rw [map_sub, map_one, h, sub_self])
    exact ⟨k, .inr (by rw [← hk, sub_add_cancel])⟩

private theorem two_not_dvd_twice_add_one (k : ℤ_[2]) : ¬ (2 : ℤ_[2]) ∣ 2 * k + 1 := by
  rw [two_dvd_iff_toZModPow_one_eq_zero]
  simp only [map_add, map_mul, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 k = a
  revert a
  decide

private theorem two_pow_not_dvd_scaled {j k n : ℕ} {x : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ^ k ∣ x)
    (hn : j + k ≤ n) : ¬ (2 : ℤ_[2]) ^ n ∣ 2 ^ j * x := by
  intro hx
  have := (pow_dvd_pow 2 hn).trans hx
  rw [pow_add] at this
  exact h ((mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).1 this)

private noncomputable def monicCubicDiscriminant (A B C : ℤ_[2]) : ℤ_[2] :=
  A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C + 18 * A * B * C - 27 * C ^ 2

private theorem disc_eq_sixteen_mul_cubic_disc (W : WeierstrassCurve ℤ_[2]) {α γ : ℤ_[2]} (h₁ : W.a₁ = 2 * α)
    (h₃ : W.a₃ = 2 * γ) :
    W.Δ = 2 ^ 4 * monicCubicDiscriminant (W.a₂ + α ^ 2) (W.a₄ + 2 * α * γ) (W.a₆ + γ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, monicCubicDiscriminant, h₁, h₃]
  ring

private theorem b6_eq_four_mul_of_even_a3 (W : WeierstrassCurve ℤ_[2]) {γ : ℤ_[2]} (h₃ : W.a₃ = 2 * γ) :
    W.b₆ = 4 * (W.a₆ + γ ^ 2) := by
  simp only [b₆, h₃]
  ring

private theorem b8_eq_of_even_a1_a3 (W : WeierstrassCurve ℤ_[2]) {α γ : ℤ_[2]} (h₁ : W.a₁ = 2 * α)
    (h₃ : W.a₃ = 2 * γ) :
    W.b₈ = 4 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - (W.a₄ + 2 * α * γ) ^ 2 := by
  simp only [b₈, h₁, h₃]
  ring

private theorem cubic_disc_odd_of_even_b_odd_c (A b c : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 1 ∣ monicCubicDiscriminant A (2 * b) (2 * c + 1) := by
  rw [two_pow_dvd_iff_toZModPow_eq_zero]
  simp only [monicCubicDiscriminant, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 A = x
  generalize PadicInt.toZModPow 1 b = y
  generalize PadicInt.toZModPow 1 c = z
  revert x y z
  decide

private theorem sixteen_not_dvd_disc_of_twice_odd_c (A b c : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 4 ∣ monicCubicDiscriminant A (2 * b) (2 * (2 * c + 1)) := by
  have h : monicCubicDiscriminant A (2 * b) (2 * (2 * c + 1)) = 2 ^ 2 * (A ^ 2 * b ^ 2 - 8 * b ^ 3 -
      2 * A ^ 3 * (2 * c + 1) + 18 * A * b * (2 * c + 1) - 27 * (2 * c + 1) ^ 2) := by
    simp only [monicCubicDiscriminant]
    ring
  rw [h]
  refine two_pow_not_dvd_scaled (k := 2) ?_ le_rfl
  rw [two_pow_dvd_iff_toZModPow_eq_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 2 A = x
  generalize PadicInt.toZModPow 2 b = y
  generalize PadicInt.toZModPow 2 c = z
  revert x y z
  decide

private theorem thirtytwo_not_dvd_scaled_cubic_disc (a s t u : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 5 ∣ monicCubicDiscriminant (a ^ 2 + 2 * s) (4 * (a + 2 * t)) (4 * (2 * u + 1)) := by
  have h : monicCubicDiscriminant (a ^ 2 + 2 * s) (4 * (a + 2 * t)) (4 * (2 * u + 1)) =
      2 ^ 4 * ((a ^ 2 + 2 * s) ^ 2 * (a + 2 * t) ^ 2 - 16 * (a + 2 * t) ^ 3 -
        (a ^ 2 + 2 * s) ^ 3 * (2 * u + 1) + 18 * (a ^ 2 + 2 * s) * (a + 2 * t) * (2 * u + 1) -
        27 * (2 * u + 1) ^ 2) := by
    simp only [monicCubicDiscriminant]
    ring
  rw [h]
  refine two_pow_not_dvd_scaled (k := 1) ?_ le_rfl
  rw [two_pow_dvd_iff_toZModPow_eq_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 a = w
  generalize PadicInt.toZModPow 1 s = x
  generalize PadicInt.toZModPow 1 t = y
  generalize PadicInt.toZModPow 1 u = z
  revert w x y z
  decide

private theorem two_dvd_a1_of_two_dvd_b2 {W : WeierstrassCurve ℤ_[2]} (h : (2 : ℤ_[2]) ∣ W.b₂) :
    (2 : ℤ_[2]) ∣ W.a₁ := by
  obtain ⟨k, hk | hk⟩ := two_adic_even_or_odd W.a₁
  · exact ⟨k, hk⟩
  · refine absurd h ?_
    rw [show W.b₂ = 2 * (2 * k ^ 2 + 2 * k + 2 * W.a₂) + 1 by simp only [b₂, hk]; ring]
    exact two_not_dvd_twice_add_one _

private theorem type_ii_two_pow_nine_not_dvd_disc : TateDiscriminantOrderLt 2 .importedTypeII 9 := by
  rintro W ⟨⟨h₃, h₄, h₆, h₂⟩, hn⟩
  simp only [Nat.cast_ofNat] at h₃ h₄ h₆ h₂ hn ⊢
  obtain ⟨α, h₁⟩ := two_dvd_a1_of_two_dvd_b2 h₂
  obtain ⟨γ, h₃⟩ := h₃
  obtain ⟨δ, h₄⟩ := h₄
  obtain ⟨ε, h₆⟩ := h₆
  obtain ⟨e, he | he⟩ := two_adic_even_or_odd ε
  · exact absurd ⟨e, by rw [h₆, he]; ring⟩ hn
  rw [disc_eq_sixteen_mul_cubic_disc W h₁ h₃, h₄, h₆, he]
  obtain ⟨g, hg | hg⟩ := two_adic_even_or_odd γ
  · subst hg
    refine two_pow_not_dvd_scaled (k := 4) ?_ (by norm_num)
    convert sixteen_not_dvd_disc_of_twice_odd_c (W.a₂ + α ^ 2) (δ + 2 * α * g) (e + g ^ 2) using 3 <;>
      ring
  · subst hg
    refine two_pow_not_dvd_scaled (k := 1) ?_ (by norm_num)
    convert cubic_disc_odd_of_even_b_odd_c (W.a₂ + α ^ 2) (δ + α * (2 * g + 1))
      (2 * e + 1 + 2 * g ^ 2 + 2 * g) using 3 <;> ring

private theorem type_iv_two_pow_eleven_not_dvd_disc : TateDiscriminantOrderLt 2 .importedTypeIV 11 := by
  rintro W ⟨⟨h₃, -, -, h₂⟩, -, h₈, h₆⟩
  simp only [Nat.cast_ofNat] at h₃ h₂ h₈ h₆ ⊢
  obtain ⟨α, h₁⟩ := two_dvd_a1_of_two_dvd_b2 h₂
  obtain ⟨γ, h₃⟩ := h₃
  rw [b6_eq_four_mul_of_even_a3 W h₃] at h₆
  rw [b8_eq_of_even_a1_a3 W h₁ h₃] at h₈
  obtain ⟨c, hc | hc⟩ := two_adic_even_or_odd (W.a₆ + γ ^ 2)
  · exact absurd ⟨c, by rw [hc]; ring⟩ h₆
  obtain ⟨b, hb | hb⟩ := two_adic_even_or_odd (W.a₄ + 2 * α * γ)
  · rw [disc_eq_sixteen_mul_cubic_disc W h₁ h₃, hb, hc]
    exact two_pow_not_dvd_scaled (cubic_disc_odd_of_even_b_odd_c _ b c) (by norm_num)
  · refine absurd ((dvd_pow_self 2 three_ne_zero).trans h₈) ?_
    rw [hb, show 4 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - (2 * b + 1) ^ 2 =
      2 * (2 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - 2 * b ^ 2 - 2 * b - 1) + 1 by ring]
    exact two_not_dvd_twice_add_one _

private theorem type_iv_star_two_pow_15_not_dvd_disc : TateDiscriminantOrderLt 2 .importedTypeIVStar 15 := by
  rintro W ⟨⟨⟨α, h₁⟩, ⟨β, h₂⟩, ⟨γ, h₃⟩, ⟨δ, h₄⟩, ⟨ε, h₆⟩⟩, hb⟩
  simp only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₆ hb ⊢
  obtain ⟨g, hg | hg⟩ := two_adic_even_or_odd γ
  · refine absurd ⟨2 * g ^ 2 + 2 * ε, ?_⟩ hb
    simp only [b₆, h₃, h₆, hg]
    ring
  subst hg
  rw [disc_eq_sixteen_mul_cubic_disc W (α := α) (γ := 2 * (2 * g + 1)) (by rw [h₁, pow_one]) (by rw [h₃]; ring),
    h₂, h₄, h₆]
  refine two_pow_not_dvd_scaled (k := 5) ?_ (by norm_num)
  convert thirtytwo_not_dvd_scaled_cubic_disc α (2 * β) (δ + α * g) (2 * ε + 2 * g ^ 2 + 2 * g)
    using 3 <;> ring

theorem two_adic_discriminant_exclusions : TwoTypeIIIVIVStarBounds :=
  ⟨type_ii_two_pow_nine_not_dvd_disc, type_iv_two_pow_eleven_not_dvd_disc, type_iv_star_two_pow_15_not_dvd_disc⟩

end ArithmeticResults
