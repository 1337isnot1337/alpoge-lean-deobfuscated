/- Reading edition
Separates the cases p = 2 and p odd to transform a cuspidal Weierstrass model with
prescribed divisibilities into one with coefficient orders at least (1,1,2,2,3).
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma sq_dvd_of_cube_dvd_sq {y : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ y ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ y := by
  have hp := PadicInt.prime_p (p := p)
  obtain ⟨z, rfl⟩ := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ three_ne_zero) h)
  have hz : (p : ℤ_[p]) ∣ z ^ 2 := by
    rw [show (p : ℤ_[p]) ^ 3 = p ^ 2 * p by ring, mul_pow] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).1 h
  rw [sq]
  exact mul_dvd_mul_left _ (hp.dvd_of_dvd_pow hz)

private lemma two_dvd_mul_one_sub (hp : p = 2) (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x * (1 - x) := by
  obtain ⟨n, hn, hx⟩ := PadicInt.exists_mem_range x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hx
  obtain ⟨k, hk⟩ := hx
  obtain rfl := eq_add_of_sub_eq hk
  subst hp
  interval_cases n
  · exact ⟨k * (1 - 2 * k), by push_cast; ring⟩
  · exact ⟨-(k * (1 + 2 * k)), by push_cast; ring⟩

private lemma is_unit_two_of_ne_two (hp : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hp ?_)
  have h2 : (p : ℤ) ∣ 2 := (PadicInt.norm_int_lt_one_iff_dvd 2).1 (by exact_mod_cast h)
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (by exact_mod_cast h2)

private lemma raise_a4_order_of_b8 {W : WeierstrassCurve ℤ_[p]}
    (hW : HasCoefficientOrders2 W 1 1 2 1 3) (hB8Dvd : (p : ℤ_[p]) ^ 3 ∣ W.b₈) :
    HasCoefficientOrders2 W 1 1 2 2 3 := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := hW
  refine ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, sq_dvd_of_cube_dvd_sq ?_, ⟨x₆, h₆⟩⟩
  have h : (p : ℤ_[p]) ^ 3 ∣ W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
      W.a₂ * W.a₃ ^ 2 := by
    rw [h₁, h₂, h₃, h₄, h₆]
    exact ⟨p ^ 2 * x₁ ^ 2 * x₆ + 4 * p * x₂ * x₆ - p * x₁ * x₃ * x₄ + p ^ 2 * x₂ * x₃ ^ 2,
      by ring⟩
  convert dvd_sub h hB8Dvd using 1
  rw [b₈]
  ring

private lemma cusp_change_odd_prime (hp : p ≠ 2) (W : WeierstrassCurve ℤ_[p])
    (hW : HasCuspAtOrigin2 W) (hB6Dvd : (p : ℤ_[p]) ^ 3 ∣ W.b₆) :
    ∃ s t : ℤ_[p], HasCoefficientOrders2 ((⟨1, 0, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 1 3 := by
  have h2 := is_unit_two_of_ne_two hp
  have h4 : IsUnit (4 : ℤ_[p]) := by simpa [show (4 : ℤ_[p]) = 2 * 2 by norm_num] using h2.mul h2
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  obtain ⟨h₃, h₄, -, hb₂⟩ := hW
  dsimp only [b₂, b₆] at *
  obtain ⟨s, rfl⟩ := h2.dvd (a := a₁)
  obtain ⟨t, rfl⟩ := h2.dvd (a := a₃)
  refine ⟨-s, -t, ?_⟩
  simp only [HasCoefficientOrders2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, pow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by ring⟩
  · convert h4.dvd_mul_left.1 (show (p : ℤ_[p]) ∣ 4 * (a₂ + s ^ 2) by convert hb₂ using 1; ring)
      using 1
    ring
  · exact ⟨0, by ring⟩
  · have ht : (p : ℤ_[p]) ∣ t := h2.dvd_mul_left.1 h₃
    convert dvd_add h₄ (dvd_mul_of_dvd_right ht (2 * s)) using 1
    ring
  · convert h4.dvd_mul_left.1 (show (p : ℤ_[p]) ^ 3 ∣ 4 * (a₆ + t ^ 2) by convert hB6Dvd using 1; ring)
      using 1
    ring

private lemma cusp_change_at_two (hp : p = 2) (W : WeierstrassCurve ℤ_[p])
    (hW : HasCuspAtOrigin2 W) (hA6Dvd : (p : ℤ_[p]) ^ 2 ∣ W.a₆) (hB6Dvd : (p : ℤ_[p]) ^ 3 ∣ W.b₆) :
    ∃ s t : ℤ_[p], HasCoefficientOrders2 ((⟨1, 0, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 1 3 := by
  have hpr := PadicInt.prime_p (p := p)
  have h2 : (2 : ℤ_[p]) = p := by subst hp; norm_num
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  obtain ⟨-, ⟨x₄, rfl⟩, -, hb₂⟩ := hW
  dsimp only [b₂, b₆] at *
  obtain ⟨τ, rfl⟩ := hA6Dvd
  obtain ⟨α, rfl⟩ : (p : ℤ_[p]) ∣ a₁ :=
    hpr.dvd_of_dvd_pow (n := 2) ((dvd_add_left ⟨2 * a₂, by linear_combination 2 * a₂ * h2⟩).1 hb₂)
  obtain ⟨β, rfl⟩ : (p : ℤ_[p]) ^ 2 ∣ a₃ :=
    sq_dvd_of_cube_dvd_sq
      ((dvd_add_left ⟨2 * τ, by linear_combination 2 * p ^ 2 * τ * h2⟩).1 hB6Dvd)
  obtain ⟨c, hc⟩ := two_dvd_mul_one_sub hp a₂
  obtain ⟨d, hd⟩ := two_dvd_mul_one_sub hp τ
  refine ⟨a₂, p * τ, ?_⟩
  simp only [HasCoefficientOrders2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, pow_one]
  refine ⟨⟨α + a₂, by linear_combination a₂ * h2⟩, ⟨c - α * a₂, by linear_combination hc⟩,
    ⟨β + τ, by linear_combination p * τ * h2⟩,
    ⟨x₄ - p * a₂ * β - p * τ * α - 2 * a₂ * τ, by ring⟩,
    ⟨d - τ * β, by linear_combination p ^ 2 * hd⟩⟩

theorem cusp_coefficient_order_improvement : CuspCoefficientOrderImprovement := by
  intro p _ W hW hA6Dvd hB8Dvd hB6Dvd
  obtain ⟨s, t, h⟩ : ∃ s t : ℤ_[p],
      HasCoefficientOrders2 ((⟨1, 0, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 1 3 := by
    rcases eq_or_ne p 2 with hp | hp
    · exact cusp_change_at_two hp W hW hA6Dvd hB6Dvd
    · exact cusp_change_odd_prime hp W hW hB6Dvd
  refine ⟨_, ⟨0, s, t, rfl⟩, raise_a4_order_of_b8 h ?_⟩
  simpa [variableChange_b₈] using hB8Dvd

end ArithmeticResults.ConductorCount2
