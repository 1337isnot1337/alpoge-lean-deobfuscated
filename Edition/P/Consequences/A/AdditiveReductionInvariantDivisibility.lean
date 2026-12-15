/- Reading edition
Derives divisibility bounds for c4 and the discriminant from Weierstrass coefficient
orders and applies them case by case to reduction types other than type I.
-/

module
public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma pow_dvd_mul_of_le_add {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma pow_dvd_pow_of_le_mul {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma pow_dvd_of_le_exponent {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma dvd_c4_of_dvd_b2_b4 {W : WeierstrassCurve R} (h₂ : q ∣ W.b₂) (h₄ : q ∣ W.b₄) :
    q ∣ W.c₄ :=
  dvd_sub (dvd_pow h₂ two_ne_zero) (h₄.mul_left 24)

private lemma pow_dvd_disc_of_b_orders {W : WeierstrassCurve R} (k₂ k₄ hLiftAux kEight : ℕ) {m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ hLiftAux ∣ W.b₆) (h₈ : q ^ kEight ∣ W.b₈)
    (hm : m ≤ k₂ * 2 + kEight ∧ m ≤ k₄ * 3 ∧ m ≤ hLiftAux * 2 ∧ m ≤ k₂ + k₄ + hLiftAux) : q ^ m ∣ W.Δ := by
  obtain ⟨hSquareEightOrder, hCubeOrder, hSixSquareOrder, hMixedOrder⟩ := hm
  have hbTwoSqbEight : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := pow_dvd_mul_of_le_add q (pow_dvd_pow_of_le_mul q h₂ le_rfl) h₈ hSquareEightOrder
  have hbTwoFourSix : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    pow_dvd_mul_of_le_add q (pow_dvd_mul_of_le_add q h₂ h₄ le_rfl) h₆ hMixedOrder
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 hbTwoSqbEight) ((pow_dvd_pow_of_le_mul q h₄ hCubeOrder).mul_left 8))
    ((pow_dvd_pow_of_le_mul q h₆ hSixSquareOrder).mul_left 27)) (hbTwoFourSix.mul_left 9)

end Divisibility

namespace ConductorCount2

variable {p : ℕ} [Fact p.Prime]

private lemma sq_dvd_of_cube_dvd_sq2 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  have hWitness := (PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 2 hx) 3).1
    (Ideal.mem_span_singleton.2 h)
  rw [PadicInt.valuation_pow] at hWitness
  exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation x hx 2).2 (by omega))

private lemma HasCuspAtOrigin2.dvd_b4_and_b6 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin2 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCuspAtOrigin2.dvd_b8 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin2 W) :
    (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  exact dvd_sub (dvd_add (dvd_sub (dvd_add (h₆.mul_left _) (h₆.mul_left _)) (h₄.mul_left _))
    ((dvd_pow h₃ two_ne_zero).mul_left _)) (dvd_pow h₄ two_ne_zero)

private lemma sq_dvd_b6_of_dvd_a3_sq_dvd_a6 {W : WeierstrassCurve ℤ_[p]} (h₃ : (p : ℤ_[p]) ∣ W.a₃)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 2 ∣ W.b₆ :=
  dvd_add (pow_dvd_pow_of_dvd h₃ 2) (h₆.mul_left 4)

private lemma HasCoefficientOrders2.dvd_c4 {W : WeierstrassCurve ℤ_[p]} {i₂ i₃ i₄ i₆ : ℕ}
    (h : HasCoefficientOrders2 W 1 i₂ i₃ i₄ i₆) (hi₂ : i₂ ≠ 0) (hi₄ : i₄ ≠ 0) :
    (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨h₁, h₂, -, h₄, -⟩ := h
  rw [pow_one] at h₁
  exact dvd_c4_of_dvd_b2_b4 _
    (dvd_add (dvd_pow h₁ two_ne_zero) (((dvd_pow_self _ hi₂).trans h₂).mul_left 4))
    (dvd_add (((dvd_pow_self _ hi₄).trans h₄).mul_left 2) (h₁.mul_right _))

private lemma HasCoefficientOrders2.pow_dvd_disc {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ m : ℕ}
    (h : HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆) (k₂ k₄ hLiftAux kEight : ℕ)
    (hk : (k₂ ≤ i₁ * 2 ∧ k₂ ≤ i₂) ∧ (k₄ ≤ i₄ ∧ k₄ ≤ i₁ + i₃) ∧ (hLiftAux ≤ i₃ * 2 ∧ hLiftAux ≤ i₆) ∧
      kEight ≤ i₁ * 2 + i₆ ∧ kEight ≤ i₂ + i₆ ∧ kEight ≤ i₁ + i₃ + i₄ ∧ kEight ≤ i₂ + i₃ * 2 ∧ kEight ≤ i₄ * 2)
    (hm : m ≤ k₂ * 2 + kEight ∧ m ≤ k₄ * 3 ∧ m ≤ hLiftAux * 2 ∧ m ≤ k₂ + k₄ + hLiftAux) :
    (p : ℤ_[p]) ^ m ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈, hCongr5, hFirstLe, hPairAux13⟩ := hk
  refine pow_dvd_disc_of_b_orders _ k₂ k₄ hLiftAux kEight ?_ ?_ ?_ ?_ hm
  · exact dvd_add (pow_dvd_pow_of_le_mul _ h₁ e₁) ((pow_dvd_of_le_exponent _ h₂ e₂).mul_left 4)
  · exact dvd_add ((pow_dvd_of_le_exponent _ h₄ e₃).mul_left 2) (pow_dvd_mul_of_le_add _ h₁ h₃ e₄)
  · exact dvd_add (pow_dvd_pow_of_le_mul _ h₃ e₅) ((pow_dvd_of_le_exponent _ h₆ e₆).mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_le_add _ (pow_dvd_pow_of_le_mul _ h₁ le_rfl) h₆ e₇
    · exact (pow_dvd_mul_of_le_add _ h₂ h₆ e₈).mul_left 4
    · exact pow_dvd_mul_of_le_add _ (pow_dvd_mul_of_le_add _ h₁ h₃ le_rfl) h₄ hCongr5
    · exact pow_dvd_mul_of_le_add _ h₂ (pow_dvd_pow_of_le_mul _ h₃ le_rfl) hFirstLe
    · exact pow_dvd_pow_of_le_mul _ h₄ hPairAux13

end ConductorCount2

variable {p : ℕ} [Fact p.Prime]

theorem non_type_i_bounds_of_star_bound : NonTypeIDivisibilityImplication := by
  intro hStarEq p _ W κ hκ hAdd2
  cases κ with
  | importedTypeI n => exact absurd rfl (hAdd2 n)
  | importedTypeII =>
    obtain ⟨hc, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.dvd_b4_and_b6
    refine ⟨dvd_c4_of_dvd_b2_b4 _ hc.2.2.2 h₄, pow_dvd_disc_of_b_orders _ 1 1 1 0
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆)
      (by rw [pow_zero]; exact one_dvd _) (by decide)⟩
  | importedTypeIII =>
    obtain ⟨hc, h₆, -⟩ := hκ
    refine ⟨dvd_c4_of_dvd_b2_b4 _ hc.2.2.2 hc.dvd_b4_and_b6.1, pow_dvd_disc_of_b_orders _ 1 1 2 1
      (by simpa using hc.2.2.2) (by simpa using hc.dvd_b4_and_b6.1) (sq_dvd_b6_of_dvd_a3_sq_dvd_a6 hc.1 h₆)
      (by simpa using hc.dvd_b8) (by decide)⟩
  | importedTypeIV =>
    obtain ⟨hc, h₆, h₈, -⟩ := hκ
    have hB6_2 := sq_dvd_b6_of_dvd_a3_sq_dvd_a6 hc.1 h₆
    have hB4 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
      refine sq_dvd_of_cube_dvd_sq2 ?_
      rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
      exact dvd_sub (pow_dvd_mul_of_le_add _ (by simpa using hc.2.2.2) hB6_2 le_rfl) (h₈.mul_left 4)
    refine ⟨dvd_c4_of_dvd_b2_b4 _ hc.2.2.2 hc.dvd_b4_and_b6.1,
      pow_dvd_disc_of_b_orders _ 1 2 2 3 (by simpa using hc.2.2.2) hB4 hB6_2 h₈ (by decide)⟩
  | importedTypeIStar n =>
    cases n with
    | zero => exact ⟨hκ.1.dvd_c4 one_ne_zero two_ne_zero, hκ.1.pow_dvd_disc 1 2 3 4 (by decide)
        (by decide)⟩
    | succ n => exact ⟨hκ.1.1.dvd_c4 one_ne_zero (by omega),
        (hStarEq p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1⟩
  | importedTypeIVStar => exact ⟨hκ.1.dvd_c4 two_ne_zero three_ne_zero, hκ.1.pow_dvd_disc 2 3 4 6
      (by decide) (by decide)⟩
  | importedTypeIIIStar => exact ⟨hκ.1.dvd_c4 two_ne_zero three_ne_zero, hκ.1.pow_dvd_disc 2 3 5 6
      (by decide) (by decide)⟩
  | importedTypeIIStar => exact ⟨hκ.1.dvd_c4 two_ne_zero four_ne_zero, hκ.1.pow_dvd_disc 2 4 5 7
      (by decide) (by decide)⟩

end ArithmeticResults
