/- Reading edition
Uses 2-adic parity decomposition and modular non-divisibility of a cubic discriminant
expression to prove that Weierstrass curves of type III and III* over ℤ_[2] satisfy 2¹⁰ ∤
Δ and 2¹⁶ ∤ Δ.
-/

module

public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

private theorem padicInt_two_even_or_odd (x : ℤ_[2]) : ∃ y, x = 2 * y ∨ x = 2 * y + 1 := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
    (PadicInt.maximalIdeal_eq_span_p (p := 2) ▸ PadicInt.sub_zmodRepr_mem x)
  have hlt : x.zmodRepr < 2 := PadicInt.zmodRepr_lt_p x
  refine ⟨y, ?_⟩
  interval_cases h : x.zmodRepr
  · left; push_cast at hy; linear_combination -hy
  · right; push_cast at hy; linear_combination -hy

private theorem toZModPow_eq_zero_of_two_pow_dvd {k : ℕ} {x : ℤ_[2]} (h : (2 : ℤ_[2]) ^ k ∣ x) :
    PadicInt.toZModPow k x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact_mod_cast h

private theorem two_pow_dvd_of_mul_two_pow {n j k : ℕ} {x y : ℤ_[2]} (h : (2 : ℤ_[2]) ^ n ∣ y)
    (hy : y = 2 ^ j * x) (hn : j + k ≤ n := by norm_num) : (2 : ℤ_[2]) ^ k ∣ x := by
  have h' := (pow_dvd_pow (2 : ℤ_[2]) hn).trans (hy ▸ h)
  rw [pow_add] at h'
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).mp h'

private theorem not_four_dvd_odd_cubic_disc (a b c : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 2 ∣ a ^ 2 * (2 * b + 1) ^ 2 - 2 * (2 * b + 1) ^ 3 - 8 * a ^ 3 * c +
      18 * a * (2 * b + 1) * c - 27 * c ^ 2 := by
  intro h
  have h := toZModPow_eq_zero_of_two_pow_dvd h
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
  generalize PadicInt.toZModPow 2 a = x, PadicInt.toZModPow 2 b = y,
    PadicInt.toZModPow 2 c = z at h
  revert x y z
  decide

private theorem typeIII_two_adic_disc_bound : TateDiscriminantOrderLt 2 .importedTypeIII 10 := by
  rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ ⟨⟨h₃, h₄, -, h₂⟩, h₆, h₈⟩ hΔ
  simp only [Nat.cast_ofNat] at h₃ h₄ h₂ h₆ h₈ hΔ
  obtain ⟨γ, rfl⟩ := h₃
  obtain ⟨δ, rfl⟩ := h₄
  obtain ⟨ε, rfl⟩ := h₆
  obtain ⟨α, rfl | rfl⟩ := padicInt_two_even_or_odd a₁
  swap
  · have h := toZModPow_eq_zero_of_two_pow_dvd (k := 1) (x := (2 * α + 1) ^ 2 + 4 * a₂)
      (by rw [pow_one]; exact h₂)
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 α = x, PadicInt.toZModPow 1 a₂ = y at h
    revert x y
    decide
  obtain ⟨g, rfl | rfl⟩ := padicInt_two_even_or_odd γ
  swap
  · have h := toZModPow_eq_zero_of_two_pow_dvd (two_pow_dvd_of_mul_two_pow (j := 4) (k := 1) hΔ
      (x := 4 * (α ^ 2 + a₂) ^ 2 * (δ + α * (2 * g + 1)) ^ 2 - 32 * (δ + α * (2 * g + 1)) ^ 3 -
        4 * (α ^ 2 + a₂) ^ 3 * ((2 * g + 1) ^ 2 + 4 * ε) +
        36 * (α ^ 2 + a₂) * (δ + α * (2 * g + 1)) * ((2 * g + 1) ^ 2 + 4 * ε) -
        27 * ((2 * g + 1) ^ 2 + 4 * ε) ^ 2)
      (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 α = x, PadicInt.toZModPow 1 a₂ = y,
      PadicInt.toZModPow 1 δ = z, PadicInt.toZModPow 1 g = u, PadicInt.toZModPow 1 ε = v at h
    revert x y z u v
    decide
  obtain ⟨d, rfl | rfl⟩ := padicInt_two_even_or_odd δ
  · exact h₈ ⟨2 * ((α ^ 2 + a₂) * (g ^ 2 + ε) - (d + α * g) ^ 2), by simp only [b₈]; ring⟩
  obtain ⟨t, ht | ht⟩ := padicInt_two_even_or_odd (α ^ 2 + a₂)
  · obtain rfl : a₂ = 2 * t - α ^ 2 := by linear_combination ht
    exact not_four_dvd_odd_cubic_disc t (d + α * g) (g ^ 2     + ε)
      (two_pow_dvd_of_mul_two_pow (j := 8) hΔ (by simp        only [Δ, b₂, b₄, b₆, b₈]; ring))
  · obtain rfl : a₂ = 2 * t + 1 - α ^ 2 := by linear_combination ht
    have h := toZModPow_eq_zero_of_two_pow_dvd (two_pow_dvd_of_mul_two_pow                 (j := 6) (k := 1) hΔ
      (x := (2 * t + 1) ^ 2 * (2 * (d + α * g) + 1) ^ 2 - 8 * (2 * (d + α * g) + 1) ^ 3 -
        4 * (2 * t + 1) ^ 3 * (g ^ 2 + ε) +
        36 * (2 * t + 1) * (2 * (d + α * g) + 1) * (g ^ 2 + ε) - 108 * (g ^ 2 + ε) ^ 2)
      (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 t = x, PadicInt.toZModPow 1 d = y,
      PadicInt.toZModPow 1 α = z, PadicInt.toZModPow 1 g = u, PadicInt.toZModPow 1 ε = v at h
    revert x y z u v
    decide

private theorem typeIIIStar_two_adic_disc_bound : TateDiscriminantOrderLt 2 .importedTypeIIIStar 16 := by
  rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hIterLin⟩ hΔ
  simp only [Nat.cast_ofNat, pow_one] at h₁ h₂ h₃ h₄ h₆ hIterLin hΔ
  obtain ⟨α, rfl⟩ := h₁
  obtain ⟨β, rfl⟩ := h₂
  obtain ⟨g, rfl⟩ := h₃
  obtain ⟨a, rfl⟩ := h₄
  obtain ⟨ε, rfl⟩ := h₆
  obtain ⟨e, rfl | rfl⟩ := padicInt_two_even_or_odd a
  · exact hIterLin ⟨e, by ring⟩
  obtain ⟨k, rfl | rfl⟩ := padicInt_two_even_or_odd α
  swap
  · have h := toZModPow_eq_zero_of_two_pow_dvd (two_pow_dvd_of_mul_two_pow (j := 10) (k := 1) hΔ
      (x := ((2 * k + 1) ^ 2 + 4 * β) ^ 2 * (2 * e + 1 + (2 * k + 1) * g) ^ 2 -
        32 * (2 * e + 1 + (2 * k + 1) * g) ^ 3 - ((2 * k + 1) ^ 2 + 4 * β) ^ 3 * (g ^ 2 + 2 * ε) +
        36 * ((2 * k + 1) ^ 2 + 4 * β) * (2 * e + 1 + (2 * k + 1) * g) * (g ^ 2 + 2 * ε) -
        108 * (g ^ 2 + 2 * ε) ^ 2)
      (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 k = x, PadicInt.toZModPow 1 β = y,
      PadicInt.toZModPow 1 e = z, PadicInt.toZModPow 1 g = u, PadicInt.toZModPow 1 ε = v at h
    revert x y z u v
    decide
  obtain ⟨m, rfl | rfl⟩ := padicInt_two_even_or_odd g
  · exact not_four_dvd_odd_cubic_disc (k ^ 2 + β) (e + 2 * k * m) (2 * m ^ 2 + ε)
      (two_pow_dvd_of_mul_two_pow (j := 14) hΔ (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
  · have h := toZModPow_eq_zero_of_two_pow_dvd (two_pow_dvd_of_mul_two_pow (j := 12) (k := 1) hΔ
      (x := 4 * (k ^ 2 + β) ^ 2 * (2 * e + 1 + 2 * k * (2 * m + 1)) ^ 2 -
        8 * (2 * e + 1 + 2 * k * (2 * m + 1)) ^ 3 -
        16 * (k ^ 2 + β) ^ 3 * ((2 * m + 1) ^ 2 + 2 * ε) +
        36 * (k ^ 2 + β) * (2 * e + 1 + 2 * k * (2 * m + 1)) * ((2 * m + 1) ^ 2 + 2 * ε) -
        27 * ((2 * m + 1) ^ 2 + 2 * ε) ^ 2)
      (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 k = x, PadicInt.toZModPow 1 β = y,
      PadicInt.toZModPow 1 e = z, PadicInt.toZModPow 1 m = u, PadicInt.toZModPow 1 ε = v at h
    revert x y z u v
    decide

theorem typeIII_and_typeIIIStar_disc_bounds : TwoTypeIIIAndIIIStarBounds :=
  ⟨typeIII_two_adic_disc_bound, typeIIIStar_two_adic_disc_bound⟩

end ArithmeticResults
