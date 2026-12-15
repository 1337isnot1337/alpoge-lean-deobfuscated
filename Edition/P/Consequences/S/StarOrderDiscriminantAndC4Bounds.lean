/- Reading edition
Shows that positive star orders imply p^(n+6) divides the discriminant, while p⁷ never
divides c4 and p³ never divides c4 for odd p.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

private theorem pow_dvd_mul_of_le_add2 {R : Type*} [CommMonoid R] {π x y : R} {i j k : ℕ}
    (hk : k ≤ i + j) (hx : π ^ i ∣ x) (hy : π ^ j ∣ y) : π ^ k ∣ x * y :=
  (pow_dvd_pow π hk).trans (pow_add π i j ▸ mul_dvd_mul hx hy)

private theorem pow_dvd_pow_of_le_mul2 {R : Type*} [CommMonoid R] {π x : R} {i k : ℕ} (m : ℕ)
    (hk : k ≤ i * m) (hx : π ^ i ∣ x) : π ^ k ∣ x ^ m :=
  (pow_dvd_pow π hk).trans (pow_mul π i m ▸ pow_dvd_pow_of_dvd hx m)

private theorem succ_pow_not_dvd_scaled_sq_sub {R : Type*} [CommRing R] [IsDomain R]
    {π x y : R} (hπ : Prime π) {j : ℕ} (hx : ¬ π ∣ x) (hy : π ^ (j + 1) ∣ y) :
    ¬ π ^ (j + 1) ∣ π ^ j * x ^ 2 - y := by
  intro h
  have h' : π ^ j * π ∣ π ^ j * x ^ 2 := by simpa [← pow_succ] using dvd_add h hy
  exact hx (hπ.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero j hπ.ne_zero)).1 h'))

private theorem odd_prime_not_dvd_four {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) : ¬ (p : ℤ_[p]) ∣ 4 := by
  intro h
  have h4 : ‖((4 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 <|
    (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h' =>
      h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow (n := 2) h'))
  have h1 := (PadicInt.norm_lt_one_iff_dvd _).2 h
  push_cast at h4
  linarith

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {n : ℕ}

private theorem star_orders_pow_dvd_b4 (h : HasStarOrders2 W n) :
    (p : ℤ_[p]) ^ ((n + 5) / 2) ∣ W.b₄ := by
  obtain ⟨⟨h₁, -, h₃, h₄, -⟩, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right h₄ _) (pow_dvd_mul_of_le_add2 (by omega) h₁ h₃)

private theorem star_orders_pow_dvd_disc (h : HasStarOrders2 W n) (hn : 1 ≤ n) :
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ := by
  have hBFourDvd := star_orders_pow_dvd_b4 h
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [b₂]
    exact dvd_add (pow_dvd_pow_of_le_mul2 2 (by omega) h₁) (dvd_mul_of_dvd_right h₂ _)
  have hDvdBSix : (p : ℤ_[p]) ^ (n + 3) ∣ W.b₆ := by
    rw [b₆]
    exact dvd_add (pow_dvd_pow_of_le_mul2 2 (by omega) h₃) (dvd_mul_of_dvd_right h₆ _)
  have hDvdBEight : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ := by
    rw [b₈]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) (pow_dvd_pow_of_le_mul2 2 (by omega) h₄)
    · exact pow_dvd_mul_of_le_add2 (by omega) (pow_dvd_pow_of_le_mul2 2 le_rfl h₁) h₆
    · exact pow_dvd_mul_of_le_add2 (by omega) (dvd_mul_of_dvd_right h₂ _) h₆
    · exact pow_dvd_mul_of_le_add2 (by omega) (pow_dvd_mul_of_le_add2 le_rfl h₁ h₃) h₄
    · exact pow_dvd_mul_of_le_add2 (by omega) h₂ (pow_dvd_pow_of_le_mul2 2 le_rfl h₃)
  rw [Δ]
  refine dvd_add (dvd_sub (dvd_sub ?_ ?_) ?_) ?_
  · exact pow_dvd_mul_of_le_add2 (by omega) (dvd_neg.2 (pow_dvd_pow_of_le_mul2 2 le_rfl hb₂)) hDvdBEight
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_le_mul2 3 (by omega) hBFourDvd) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_le_mul2 2 (by omega) hDvdBSix) _
  · exact pow_dvd_mul_of_le_add2 (by omega)
      (pow_dvd_mul_of_le_add2 le_rfl (dvd_mul_of_dvd_right hb₂ _) hBFourDvd) hDvdBSix

private theorem star_orders_two_pow_seven_not_dvd_c4 {W : WeierstrassCurve ℤ_[2]}
    (h : HasStarOrders2 W n) (hn : 1 ≤ n) : ¬ ((2 : ℕ) : ℤ_[2]) ^ 7 ∣ W.c₄ := by
  have hπ : ((2 : ℕ) : ℤ_[2]) = 2 := Nat.cast_ofNat
  have hprime : Prime ((2 : ℕ) : ℤ_[2]) := PadicInt.prime_p
  have hBFourDvd : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ W.b₄ :=
    (pow_dvd_pow _ (by omega)).trans (star_orders_pow_dvd_b4 h)
  obtain ⟨⟨h₁, h₂, h₃, h₄, -⟩, h₂'⟩ := h
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hb' : ¬ ((2 : ℕ) : ℤ_[2]) ∣ b := by
    rintro ⟨d, rfl⟩
    exact h₂' ⟨d, by rw [hb]; ring⟩
  by_cases ha₂ : ((2 : ℕ) : ℤ_[2]) ∣ a
  · obtain ⟨a', rfl⟩ := ha₂
    obtain ⟨u, hu⟩ := (pow_dvd_pow _ (by omega : 3 ≤ (n + 5) / 2)).trans h₄
    obtain ⟨v, hvEq⟩ := (pow_dvd_pow _ (by omega : 2 ≤ (n + 4) / 2)).trans h₃
    have hc₄ : W.c₄ = ((2 : ℕ) : ℤ_[2]) ^ 6 * (((2 : ℕ) : ℤ_[2]) * a' ^ 2 + b) ^ 2 -
        24 * W.b₄ := by
      rw [c₄, b₂, ha, hb, hπ]
      ring
    have hDvdBFour : ((2 : ℕ) : ℤ_[2]) ^ (6 + 1) ∣ 24 * W.b₄ :=
      ⟨3 * (u + a' * v), by rw [b₄, hu, hvEq, ha, hπ]; ring⟩
    rw [hc₄]
    refine succ_pow_not_dvd_scaled_sq_sub hprime (fun hc => hb' ?_) hDvdBFour
    exact (dvd_add_right (dvd_mul_right _ (a' ^ 2))).1 hc
  · have hc₄ : W.c₄ = ((2 : ℕ) : ℤ_[2]) ^ 4 * (a ^ 2 + ((2 : ℕ) : ℤ_[2]) * b) ^ 2 -
        24 * W.b₄ := by
      rw [c₄, b₂, ha, hb, hπ]
      ring
    obtain ⟨t, ht⟩ := hBFourDvd
    have hDvdBFour : ((2 : ℕ) : ℤ_[2]) ^ (4 + 1) ∣ 24 * W.b₄ := ⟨6 * t, by rw [ht, hπ]; ring⟩
    refine mt ((pow_dvd_pow _ (by norm_num : 4 + 1 ≤ 7)).trans ·) ?_
    rw [hc₄]
    refine succ_pow_not_dvd_scaled_sq_sub hprime (fun hc => ha₂ ?_) hDvdBFour
    exact hprime.dvd_of_dvd_pow (n := 2) ((dvd_add_left (dvd_mul_right _ b)).1 hc)

private theorem star_orders_odd_cube_not_dvd_c4 (h : HasStarOrders2 W n) (hn : 1 ≤ n)
    (hp : p ≠ 2) : ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄ := by
  have hprime : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨t, ht⟩ := (pow_dvd_pow _ (by omega : 3 ≤ (n + 5) / 2)).trans
    (star_orders_pow_dvd_b4 h)
  obtain ⟨⟨h₁, h₂, -, -, -⟩, h₂'⟩ := h
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hb' : ¬ (p : ℤ_[p]) ∣ b := by
    rintro ⟨d, rfl⟩
    exact h₂' ⟨d, by rw [hb]; ring⟩
  have hc₄ : W.c₄ = (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) * a ^ 2 + 4 * b) ^ 2 - 24 * W.b₄ := by
    rw [c₄, b₂, ha, hb]
    ring
  rw [hc₄]
  refine succ_pow_not_dvd_scaled_sq_sub hprime (fun hc => ?_) ⟨24 * t, by rw [ht]; ring⟩
  have hpDvdFourB : (p : ℤ_[p]) ∣ 4 * b := (dvd_add_right (dvd_mul_right _ (a ^ 2))).1 hc
  exact (hprime.dvd_or_dvd hpDvdFourB).elim (odd_prime_not_dvd_four hp) hb'

theorem star_invariant_bounds : StarInvariantBounds := by
  intro p _ W n hn h
  refine ⟨star_orders_pow_dvd_disc h hn, ?_, star_orders_odd_cube_not_dvd_c4 h hn⟩
  rcases eq_or_ne p 2 with rfl | hp
  · exact star_orders_two_pow_seven_not_dvd_c4 h hn
  · exact mt ((pow_dvd_pow _ (by norm_num : 3 ≤ 7)).trans ·)
      (star_orders_odd_cube_not_dvd_c4 h hn hp)

end ArithmeticResults.ConductorCount2
