/- Reading edition
Isolates terms of least 3-adic order in the discriminant to prove strict order bounds of
12, 13 and 14 for types IV*, III* and II*, respectively.
-/

module
public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ConductorCount2 WeierstrassCurve

section AuxEstimates4

variable {R : Type*} [CommRing R] {q x y c : R} {i j k l m : ℕ}

private lemma pow_dvd_mul_of_le_add (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma exact_pow_dvd_add_of_higher_dvd (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma pow_not_dvd_add_of_exact_divisibility (hk : m < k) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ (m + 1) ∣ y) : ¬ q ^ k ∣ x + y :=
  fun h ↦ (exact_pow_dvd_add_of_higher_dvd hx hy).2 ((pow_dvd_pow q hk).trans h)

private lemma exact_pow_dvd_unit_mul_iff (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma exact_pow_dvd_neg_iff :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable (W : WeierstrassCurve R)

private lemma pow_dvd_b2 (h₁ : q ^ i ∣ W.a₁) (h₂ : q ^ j ∣ W.a₂) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₂ := by
  rw [b₂, sq]
  exact dvd_add (pow_dvd_mul_of_le_add hi h₁ h₁) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₂) 4)

private lemma pow_dvd_b4 (h₁ : q ^ i ∣ W.a₁) (h₃ : q ^ j ∣ W.a₃) (h₄ : q ^ l ∣ W.a₄)
    (hij : k ≤ i + j) (hl : k ≤ l) : q ^ k ∣ W.b₄ :=
  dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow q hl).trans h₄) 2) (pow_dvd_mul_of_le_add hij h₁ h₃)

private lemma pow_dvd_b6 (h₃ : q ^ i ∣ W.a₃) (h₆ : q ^ j ∣ W.a₆) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₆ := by
  rw [b₆, sq]
  exact dvd_add (pow_dvd_mul_of_le_add hi h₃ h₃) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₆) 4)

private lemma pow_dvd_b8_of_b_invariants (hu : IsUnit (4 : R)) (h₂ : q ^ i ∣ W.b₂) (h₆ : q ^ j ∣ W.b₆)
    (h₄ : q ^ l ∣ W.b₄) (hij : k ≤ i + j) (hl : k ≤ l + l) : q ^ k ∣ W.b₈ := by
  rw [← hu.dvd_mul_left, b_relation, sq]
  exact dvd_sub (pow_dvd_mul_of_le_add hij h₂ h₆) (pow_dvd_mul_of_le_add hl h₄ h₄)

private lemma exact_pow_dvd_b8_of_b_invariants (hu : IsUnit (4 : R))
    (h : q ^ k ∣ W.b₂ * W.b₆ - W.b₄ ^ 2 ∧ ¬ q ^ (k + 1) ∣ W.b₂ * W.b₆ - W.b₄ ^ 2) :
    q ^ k ∣ W.b₈ ∧ ¬ q ^ (k + 1) ∣ W.b₈ := by
  rwa [← b_relation, exact_pow_dvd_unit_mul_iff hu] at h

variable [IsDomain R]

private lemma pow_succ_dvd_pow_mul_iff (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma exact_pow_dvd_mul (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, hvSpec⟩ := hy
  rw [pow_succ_dvd_pow_mul_iff hq] at hu hvSpec
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    pow_succ_dvd_pow_mul_iff hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu hvSpec⟩

private lemma exact_pow_dvd_cube (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) :
    q ^ (m + (m + m)) ∣ x * (x * x) ∧ ¬ q ^ (m + (m + m) + 1) ∣ x * (x * x) :=
  exact_pow_dvd_mul hq hx (exact_pow_dvd_mul hq hx hx)

end AuxEstimates4

private lemma three_prime_in_three_adics : Prime ((3 : ℕ) : ℤ_[3]) := PadicInt.prime_p

private lemma two_isUnit_in_three_adics : IsUnit (2 : ℤ_[3]) := by
  have h : ¬ ((3 : ℕ) : ℤ) ∣ 2 := by norm_num
  have hu := PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one ((2 : ℤ) : ℤ_[3]))
    (not_lt.1 fun h' ↦ h ((PadicInt.norm_int_lt_one_iff_dvd 2).1 h'))
  simpa using hu

private lemma four_isUnit_in_three_adics : IsUnit (4 : ℤ_[3]) := by
  simpa [show (4 : ℤ_[3]) = 2 ^ 2 by norm_num] using two_isUnit_in_three_adics.pow 2

private lemma eight_isUnit_in_three_adics : IsUnit (8 : ℤ_[3]) := by
  simpa [show (8 : ℤ_[3]) = 2 ^ 3 by norm_num] using two_isUnit_in_three_adics.pow 3

private lemma three_sq_dvd_nine : ((3 : ℕ) : ℤ_[3]) ^ 2 ∣ 9 := ⟨1, by norm_num⟩

private lemma exact_three_pow_dvd_twenty_seven :
    ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ 27 ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ 27 := by
  rw [show (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 * 1 by norm_num,
    pow_succ_dvd_pow_mul_iff three_prime_in_three_adics]
  exact ⟨dvd_mul_right _ _, three_prime_in_three_adics.not_dvd_one⟩

private lemma exact_three_pow_dvd_neg_27_mul_sq {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m)) ∣ -(27 * (x * x)) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m) + 1) ∣ -(27 * (x * x)) :=
  exact_pow_dvd_neg_iff.2 <|
    exact_pow_dvd_mul three_prime_in_three_adics exact_three_pow_dvd_twenty_seven (exact_pow_dvd_mul three_prime_in_three_adics hx hx)

private lemma exact_three_pow_dvd_neg_8_mul_cube {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m)) ∣ -(8 * (x * (x * x))) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m) + 1) ∣ -(8 * (x * (x * x))) :=
  exact_pow_dvd_neg_iff.2 <|
    (exact_pow_dvd_unit_mul_iff eight_isUnit_in_three_adics).2 (exact_pow_dvd_cube three_prime_in_three_adics hx)

private lemma exact_three_pow_dvd_neg_sq_mul {x y : ℤ_[3]} {m n : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ n ∣ y ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (n + 1) ∣ y) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + m + n) ∣ -(x * x * y) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + m + n + 1) ∣ -(x * x * y) :=
  exact_pow_dvd_neg_iff.2 <|
    exact_pow_dvd_mul three_prime_in_three_adics (exact_pow_dvd_mul three_prime_in_three_adics hx hx) hy

private lemma three_pow_dvd_nine_mul_triple {x y z : ℤ_[3]} {i j l k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hz : ((3 : ℕ) : ℤ_[3]) ^ l ∣ z) (hk : k ≤ 2 + (i + j + l)) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ 9 * (x * y * z) :=
  pow_dvd_mul_of_le_add hk three_sq_dvd_nine
    (pow_dvd_mul_of_le_add le_rfl (pow_dvd_mul_of_le_add le_rfl hx hy) hz)

private lemma three_pow_dvd_neg_sq_mul {x y : ℤ_[3]} {i j k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hk : k ≤ i + i + j) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(x * x * y) :=
  dvd_neg.2 (pow_dvd_mul_of_le_add hk (pow_dvd_mul_of_le_add le_rfl hx hx) hy)

private lemma three_pow_dvd_neg_8_mul_cube {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ i + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(8 * (x * (x * x))) :=
  dvd_neg.2 (dvd_mul_of_dvd_right (pow_dvd_mul_of_le_add hk hx (pow_dvd_mul_of_le_add le_rfl hx hx)) 8)

private lemma three_pow_dvd_neg_27_mul_sq {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ 3 + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(27 * (x * x)) :=
  dvd_neg.2 (pow_dvd_mul_of_le_add hk exact_three_pow_dvd_twenty_seven.1 (pow_dvd_mul_of_le_add le_rfl hx hx))

section Discriminant

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private lemma disc_eq_b2_sq_b8_term_first : W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
    (-(8 * (W.b₄ * (W.b₄ * W.b₄))) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma disc_eq_b4_cube_term_first : W.Δ = -(8 * (W.b₄ * (W.b₄ * W.b₄))) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma disc_eq_b6_sq_term_first : W.Δ = -(27 * (W.b₆ * W.b₆)) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(8 * (W.b₄ * (W.b₄ * W.b₄))) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

end Discriminant

private lemma three_adic_type_iv_star_disc_lt_12 : TateDiscriminantOrderLt 3 .importedTypeIVStar 12 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hASixCond2⟩
  have hb₂ := pow_dvd_b2 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have hbFourVal2 := pow_dvd_b4 W (k := 3) h₁ h₃ h₄ (by norm_num) le_rfl
  have hbSixVal2 : ((3 : ℕ) : ℤ_[3]) ^ 4 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₆ :=
    ⟨pow_dvd_b6 W h₃ h₆ (by norm_num) le_rfl, hASixCond2⟩
  by_cases hbFourDvd2 : ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄
  · by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
    · have hbEightVal2 := pow_dvd_b8_of_b_invariants W (k := 7) four_isUnit_in_three_adics h₂' hbSixVal2.1 hbFourDvd2 (by norm_num) (by norm_num)
      rw [disc_eq_b6_sq_term_first]
      refine pow_not_dvd_add_of_exact_divisibility (by norm_num) (exact_three_pow_dvd_neg_27_mul_sq hbSixVal2)
        (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul h₂' hbEightVal2 ?_) (three_pow_dvd_neg_8_mul_cube hbFourDvd2 ?_))
          (three_pow_dvd_nine_mul_triple h₂' hbFourDvd2 hbSixVal2.1 ?_)) <;> norm_num
    · have hbEightVal2 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 4) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 4 + 1) ∣ W.b₈ := by
        refine exact_pow_dvd_b8_of_b_invariants W four_isUnit_in_three_adics ?_
        rw [sub_eq_add_neg, sq]
        exact exact_pow_dvd_add_of_higher_dvd (exact_pow_dvd_mul three_prime_in_three_adics ⟨hb₂, h₂'⟩ hbSixVal2)
          (dvd_neg.2 (pow_dvd_mul_of_le_add (by norm_num) hbFourDvd2 hbFourDvd2))
      rw [disc_eq_b2_sq_b8_term_first]
      refine pow_not_dvd_add_of_exact_divisibility (by norm_num) (exact_three_pow_dvd_neg_sq_mul ⟨hb₂, h₂'⟩ hbEightVal2)
        (dvd_add (dvd_add (three_pow_dvd_neg_8_mul_cube hbFourDvd2 ?_) (three_pow_dvd_neg_27_mul_sq hbSixVal2.1 ?_))
          (three_pow_dvd_nine_mul_triple hb₂ hbFourDvd2 hbSixVal2.1 ?_)) <;> norm_num
  · have hbEightVal2 := pow_dvd_b8_of_b_invariants W (k := 6) four_isUnit_in_three_adics hb₂ hbSixVal2.1 hbFourVal2 (by norm_num) (by norm_num)
    rw [disc_eq_b4_cube_term_first]
    refine pow_not_dvd_add_of_exact_divisibility (by norm_num) (exact_three_pow_dvd_neg_8_mul_cube ⟨hbFourVal2, hbFourDvd2⟩)
      (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul hb₂ hbEightVal2 ?_) (three_pow_dvd_neg_27_mul_sq hbSixVal2.1 ?_))
        (three_pow_dvd_nine_mul_triple hb₂ hbFourVal2 hbSixVal2.1 ?_)) <;> norm_num

private lemma three_adic_type_iii_star_disc_lt_13 : TateDiscriminantOrderLt 3 .importedTypeIIIStar 13 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hbFourDvd2⟩
  have hb₂ := pow_dvd_b2 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have hbFourVal2 : ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ W.b₄ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄ := by
    rw [b₄]
    exact exact_pow_dvd_add_of_higher_dvd ((exact_pow_dvd_unit_mul_iff two_isUnit_in_three_adics).2 ⟨h₄, hbFourDvd2⟩)
      (pow_dvd_mul_of_le_add (by norm_num) h₁ h₃)
  have hbSixVal2 := pow_dvd_b6 W (k := 5) h₃ h₆ (by norm_num) le_rfl
  have hbEightVal2 := pow_dvd_b8_of_b_invariants W (k := 6) four_isUnit_in_three_adics hb₂ hbSixVal2 hbFourVal2.1 (by norm_num) (by norm_num)
  rw [disc_eq_b4_cube_term_first]
  refine pow_not_dvd_add_of_exact_divisibility (by norm_num) (exact_three_pow_dvd_neg_8_mul_cube hbFourVal2)
    (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul hb₂ hbEightVal2 ?_) (three_pow_dvd_neg_27_mul_sq hbSixVal2 ?_))
      (three_pow_dvd_nine_mul_triple hb₂ hbFourVal2.1 hbSixVal2 ?_)) <;> norm_num

private lemma three_adic_type_ii_star_disc_lt_14 : TateDiscriminantOrderLt 3 .importedTypeIIStar 14 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hASixCond2⟩
  have hb₂ := pow_dvd_b2 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have hbFourVal2 := pow_dvd_b4 W (k := 4) h₁ h₃ h₄ (by norm_num) le_rfl
  have hbSixVal2 : ((3 : ℕ) : ℤ_[3]) ^ 5 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (5 + 1) ∣ W.b₆ := by
    rw [b₆, add_comm, sq]
    exact exact_pow_dvd_add_of_higher_dvd ((exact_pow_dvd_unit_mul_iff four_isUnit_in_three_adics).2 ⟨h₆, hASixCond2⟩)
      (pow_dvd_mul_of_le_add (by norm_num) h₃ h₃)
  by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
  · have hbEightVal2 := pow_dvd_b8_of_b_invariants W (k := 8) four_isUnit_in_three_adics h₂' hbSixVal2.1 hbFourVal2 (by norm_num) (by norm_num)
    by_cases hbFourDvd2 : ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₄
    · rw [disc_eq_b6_sq_term_first]
      refine pow_not_dvd_add_of_exact_divisibility (by norm_num) (exact_three_pow_dvd_neg_27_mul_sq hbSixVal2)
        (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul h₂' hbEightVal2 ?_) (three_pow_dvd_neg_8_mul_cube hbFourDvd2 ?_))
          (three_pow_dvd_nine_mul_triple h₂' hbFourDvd2 hbSixVal2.1 ?_)) <;> norm_num
    · rw [disc_eq_b4_cube_term_first]
      refine pow_not_dvd_add_of_exact_divisibility (by norm_num) (exact_three_pow_dvd_neg_8_mul_cube ⟨hbFourVal2, hbFourDvd2⟩)
        (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul h₂' hbEightVal2 ?_) (three_pow_dvd_neg_27_mul_sq hbSixVal2.1 ?_))
          (three_pow_dvd_nine_mul_triple h₂' hbFourVal2 hbSixVal2.1 ?_)) <;> norm_num
  · have hbEightVal2 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 5) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 5 + 1) ∣ W.b₈ := by
      refine exact_pow_dvd_b8_of_b_invariants W four_isUnit_in_three_adics ?_
      rw [sub_eq_add_neg, sq]
      exact exact_pow_dvd_add_of_higher_dvd (exact_pow_dvd_mul three_prime_in_three_adics ⟨hb₂, h₂'⟩ hbSixVal2)
        (dvd_neg.2 (pow_dvd_mul_of_le_add (by norm_num) hbFourVal2 hbFourVal2))
    rw [disc_eq_b2_sq_b8_term_first]
    refine pow_not_dvd_add_of_exact_divisibility (by norm_num) (exact_three_pow_dvd_neg_sq_mul ⟨hb₂, h₂'⟩ hbEightVal2)
      (dvd_add (dvd_add (three_pow_dvd_neg_8_mul_cube hbFourVal2 ?_) (three_pow_dvd_neg_27_mul_sq hbSixVal2.1 ?_))
        (three_pow_dvd_nine_mul_triple hb₂ hbFourVal2 hbSixVal2.1 ?_)) <;> norm_num

theorem three_adic_exceptional_star_bounds : ThreeExceptionalStarBounds :=
  ⟨three_adic_type_iv_star_disc_lt_12, three_adic_type_iii_star_disc_lt_13, three_adic_type_ii_star_disc_lt_14⟩

end ArithmeticResults
