/- Reading edition
Uses a quadratic identity for the x-coordinate of a sum and p-adic norm estimates to prove
that prime divisibility of point denominators survives negation and addition.
-/

module
public import P.Consequences.E.EllipticIntegralityAndPrimitiveDivisors

public section

namespace ArithmeticResults

open WeierstrassCurve

private lemma one_lt_padic_norm_iff_dvd_den {p : ℕ} [Fact p.Prime] (x : ℚ) :
    1 < padicNorm p x ↔ p ∣ x.den := by
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hx : padicNorm p x = padicNorm p x.num / padicNorm p x.den := by
    rw [← padicNorm.div, Rat.num_div_den]
  constructor
  · intro h
    by_contra hd
    rw [hx, (padicNorm.nat_eq_one_iff x.den).mpr hd, div_one] at h
    exact absurd (padicNorm.of_int x.num) (not_le.mpr h)
  · intro hd
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h1 : p ∣ x.num.natAbs := Int.natCast_dvd.mp hn
      exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp
        (Nat.Coprime.coprime_dvd_left h1 x.reduced)) hd
    rw [hx, (padicNorm.int_eq_one_iff x.num).mpr hnum]
    have hlt : padicNorm p x.den < 1 := (padicNorm.nat_lt_one_iff x.den).mpr hd
    have hpos : 0 < padicNorm p x.den :=
      lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hden).symm
    exact one_lt_one_div hpos hlt

private lemma padic_norm_list_sum_lt {p : ℕ} [Fact p.Prime] {t : ℚ} (ht : 0 < t) :
    ∀ l : List ℚ, (∀ q ∈ l, padicNorm p q < t) → padicNorm p l.sum < t
  | [], _ => by simpa using ht
  | q :: l, h => by
    rw [List.sum_cons]
    exact lt_of_le_of_lt padicNorm.nonarchimedean
      (max_lt (h q (by simp)) (padic_norm_list_sum_lt ht l fun r hr => h r (by simp [hr])))

private lemma padic_norm_monomial_lt_product_sq {p : ℕ} [Fact p.Prime] {a b u : ℚ}
    (ha : 1 < padicNorm p a) (hb : 1 < padicNorm p b) (hu : padicNorm p u ≤ 1)
    (c : ℤ) {i j k : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hij : i + j ≤ 3) :
    padicNorm p (c * a ^ i * b ^ j * u ^ k) < padicNorm p ((a * b) ^ 2) := by
  simp only [padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm p)]
  have ha0 : 0 < padicNorm p a := by linarith
  have hNonneg6 : 0 < padicNorm p b := by linarith
  have hc := padicNorm.of_int (p := p) c
  have hk : padicNorm p u ^ k ≤ 1 := pow_le_one₀ (padicNorm.nonneg u) hu
  have hkReal : 0 ≤ padicNorm p u ^ k := pow_nonneg (padicNorm.nonneg u) k
  have hai : padicNorm p a ^ i ≤ padicNorm p a ^ 2 := pow_le_pow_right₀ ha.le hi
  have hbj : padicNorm p b ^ j ≤ padicNorm p b ^ 2 := pow_le_pow_right₀ hb.le hj
  have hPos32 : 0 < padicNorm p a ^ i := pow_pos ha0 i
  have hProductNonzero : 0 < padicNorm p b ^ j := pow_pos hNonneg6 j
  have hmono : padicNorm p a ^ i * padicNorm p b ^ j < padicNorm p a ^ 2 * padicNorm p b ^ 2 := by
    rcases Nat.lt_or_ge i 2 with h | h
    · have h' := pow_lt_pow_right₀ ha h
      nlinarith [mul_le_mul_of_nonneg_left hbj (pow_pos ha0 2).le]
    · have h' := pow_lt_pow_right₀ hb (show j < 2 by omega)
      nlinarith [mul_le_mul_of_nonneg_right hai hProductNonzero.le]
  calc padicNorm p c * padicNorm p a ^ i * padicNorm p b ^ j * padicNorm p u ^ k
      = (padicNorm p c * padicNorm p u ^ k) * (padicNorm p a ^ i * padicNorm p b ^ j) := by ring
    _ ≤ 1 * (padicNorm p a ^ i * padicNorm p b ^ j) :=
        mul_le_mul_of_nonneg_right (by simpa using mul_le_mul hc hk hkReal zero_le_one)
          (mul_pos hPos32 hProductNonzero).le
    _ < (padicNorm p a * padicNorm p b) ^ 2 := by rw [one_mul, mul_pow]; exact hmono

private lemma one_lt_padic_norm_of_add_quadratic {p : ℕ} [Fact p.Prime] {A B : ℤ} {a b u : ℚ}
    (ha : 1 < padicNorm p a) (hb : 1 < padicNorm p b)
    (hu : (a - b) ^ 2 * u ^ 2 - 2 * ((a + b) * (a * b + A) + 2 * B) * u
      + ((a * b - A) ^ 2 - 4 * B * (a + b)) = 0) :
    1 < padicNorm p u := by
  refine not_le.mp fun hle => ?_
  have key : (a * b) ^ 2 = ([((2 : ℤ), 2, 1, 1), (2, 1, 2, 1), (2 * A, 1, 0, 1),
      (2 * A, 0, 1, 1), (4 * B, 0, 0, 1), (-1, 2, 0, 2), (2, 1, 1, 2), (-1, 0, 2, 2),
      (2 * A, 1, 1, 0), (-A ^ 2, 0, 0, 0), (4 * B, 1, 0, 0), (4 * B, 0, 1, 0)].map
        fun e : ℤ × ℕ × ℕ × ℕ => (e.1 : ℚ) * a ^ e.2.1 * b ^ e.2.2.1 * u ^ e.2.2.2).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linear_combination hu
  have hpos : 0 < padicNorm p ((a * b) ^ 2) := by
    rw [IsAbsoluteValue.abv_pow (padicNorm p), padicNorm.mul]
    have : 0 < padicNorm p a * padicNorm p b := mul_pos (by linarith) (by linarith)
    positivity
  refine lt_irrefl (padicNorm p ((a * b) ^ 2)) ?_
  conv_lhs => rw [key]
  refine padic_norm_list_sum_lt hpos _ fun q hq => ?_
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hq <;>
    exact padic_norm_monomial_lt_product_sq ha hb hle _ (by norm_num) (by norm_num) (by norm_num)

private lemma short_curve_add_x {A B : ℤ} (a b ℓ : ℚ) :
    (shortWeierstrassCurve A B).toAffine.addX a b ℓ = ℓ ^ 2 - a - b := by
  simp [shortWeierstrassCurve]

private lemma short_curve_neg_y2 {A B : ℤ} (x y : ℚ) :
    (shortWeierstrassCurve A B).toAffine.negY x y = -y := by
  simp [shortWeierstrassCurve]

private lemma short_curve_equation_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (Affine.equation_iff x y).mp h.1
  simp only [shortWeierstrassCurve] at h'
  linear_combination h'

private lemma short_curve_add_x_quadratic {A B : ℤ} {a b y₁ y₂ : ℚ}
    (h₁ : y₁ ^ 2 = a ^ 3 + A * a + B) (h₂ : y₂ ^ 2 = b ^ 3 + A * b + B)
    (hxy : ¬(a = b ∧ y₁ = (shortWeierstrassCurve A B).toAffine.negY b y₂)) :
    (a - b) ^ 2 * ((shortWeierstrassCurve A B).toAffine.addX a b
        ((shortWeierstrassCurve A B).toAffine.slope a b y₁ y₂)) ^ 2
      - 2 * ((a + b) * (a * b + A) + 2 * B) *
        (shortWeierstrassCurve A B).toAffine.addX a b ((shortWeierstrassCurve A B).toAffine.slope a b y₁ y₂)
      + ((a * b - A) ^ 2 - 4 * B * (a + b)) = 0 := by
  rw [short_curve_add_x]
  rcases eq_or_ne a b with rfl | hab
  · have hNonzero : y₁ ≠ (shortWeierstrassCurve A B).toAffine.negY a y₂ := fun h => hxy ⟨rfl, h⟩
    have hne' : y₁ ≠ -y₂ := by rwa [short_curve_neg_y2] at hNonzero
    have hy : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp (h₁.trans h₂.symm)).resolve_right hne'
    subst hy
    have hy0 : y₁ ≠ 0 := fun h => hne' (by rw [h, neg_zero])
    have hℓ : (shortWeierstrassCurve A B).toAffine.slope a a y₁ y₁ * (2 * y₁) = 3 * a ^ 2 + A := by
      rw [Affine.slope_of_Y_ne rfl hNonzero, short_curve_neg_y2,
        show y₁ - -y₁ = 2 * y₁ by ring, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy0)]
      simp [shortWeierstrassCurve]
    generalize (shortWeierstrassCurve A B).toAffine.slope a a y₁ y₁ = ℓ at hℓ ⊢
    refine eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero 2 hy0) ?_
    linear_combination ((a * a - A) ^ 2 - 4 * B * (a + a) + 8 * a * (a ^ 3 + A * a + B)) * h₁
      - (a ^ 3 + A * a + B) * (ℓ * (2 * y₁) + 3 * a ^ 2 + A) * hℓ
  · have hℓ : (shortWeierstrassCurve A B).toAffine.slope a b y₁ y₂ * (a - b) = y₁ - y₂ := by
      rw [Affine.slope_of_X_ne hab, div_mul_cancel₀ _ (sub_ne_zero.mpr hab)]
    generalize (shortWeierstrassCurve A B).toAffine.slope a b y₁ y₂ = ℓ at hℓ ⊢
    refine eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero 2 (sub_ne_zero.mpr hab)) ?_
    linear_combination (ℓ * (a - b) + y₁ - y₂) *
        ((ℓ ^ 2 - a - b) * (a - b) ^ 2 - ((a + b) * (a * b + A) + 2 * B) - 2 * y₁ * y₂) * hℓ
      + ((ℓ ^ 2 - a - b) * (a - b) ^ 2 - ((a + b) * (a * b + A) + 2 * B) - 2 * y₁ * y₂
          + 4 * y₂ ^ 2) * h₁
      + ((ℓ ^ 2 - a - b) * (a - b) ^ 2 - ((a + b) * (a * b + A) + 2 * B) - 2 * y₁ * y₂
          + 4 * (a ^ 3 + A * a + B)) * h₂

theorem prime_dvd_den_neg_and_add : DenominatorPrimeSubgroup := by
  intro A B _ p hp P Q hP hQ
  have := Fact.mk hp
  refine ⟨?_, ?_⟩
  · cases P <;> exact hP
  · cases P with
    | zero => exact hQ
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => exact hP
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrassCurve A B).toAffine.negY x₂ y₂
        · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
          exact dvd_zero p
        · rw [Affine.Point.add_some hxy]
          change p ∣ x₁.den at hP
          change p ∣ x₂.den at hQ
          change p ∣ ((shortWeierstrassCurve A B).toAffine.addX x₁ x₂
            ((shortWeierstrassCurve A B).toAffine.slope x₁ x₂ y₁ y₂)).den
          rw [← one_lt_padic_norm_iff_dvd_den] at hP hQ ⊢
          exact one_lt_padic_norm_of_add_quadratic hP hQ
            (short_curve_add_x_quadratic (short_curve_equation_of_nonsingular h₁) (short_curve_equation_of_nonsingular h₂) hxy)

end ArithmeticResults
