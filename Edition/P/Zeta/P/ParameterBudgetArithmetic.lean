/- Reading edition
Develops a calculus of bounds x ≤ Bⁱ·Tʲ closed under products, sums, powers and
logarithms, then uses it to verify the numerical error and volume budgets for scale
parameters.
-/

module

public import P.Zeta.G.GoodPointAssembly

@[expose] public section

noncomputable section

namespace ZetaTheory.RealizationSystem.ParameterBudget

variable {B T : ℝ}

def IsMonomialBounded (B T x : ℝ) (i j : ℕ) : Prop := 0 ≤ x ∧ x ≤ B ^ i * T ^ j

theorem IsMonomialBounded.mono (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j i' j' : ℕ} (h : IsMonomialBounded B T x i j)
    (hi : i ≤ i') (hj : j ≤ j') : IsMonomialBounded B T x i' j' :=
  ⟨h.1, h.2.trans (mul_le_mul (pow_le_pow_right₀ hB hi) (pow_le_pow_right₀ (by linarith) hj)
    (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))⟩

theorem IsMonomialBounded.mul (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : IsMonomialBounded B T x i j)
    (hy : IsMonomialBounded B T y k l) : IsMonomialBounded B T (x * y) (i + k) (j + l) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ (B ^ i * T ^ j) * (B ^ k * T ^ l) :=
        mul_le_mul hx.2 hy.2 hy.1 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    _ = B ^ (i + k) * T ^ (j + l) := by ring

theorem IsMonomialBounded.add (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : IsMonomialBounded B T x i j)
    (hy : IsMonomialBounded B T y k l) : IsMonomialBounded B T (x + y) (max i k) (max j l + 1) := by
  have hx' := hx.mono hB hT (le_max_left i k) (le_max_left j l)
  have hy' := hy.mono hB hT (le_max_right i k) (le_max_right j l)
  have h0 : 0 ≤ B ^ max i k * T ^ max j l :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  calc x + y ≤ B ^ max i k * T ^ max j l + B ^ max i k * T ^ max j l := add_le_add hx'.2 hy'.2
    _ ≤ T * (B ^ max i k * T ^ max j l) := by nlinarith
    _ = B ^ max i k * T ^ (max j l + 1) := by ring

theorem IsMonomialBounded.pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : IsMonomialBounded B T x i j) (n : ℕ) :
    IsMonomialBounded B T (x ^ n) (i * n) (j * n) := by
  refine ⟨pow_nonneg hx.1 n, ?_⟩
  calc x ^ n ≤ (B ^ i * T ^ j) ^ n := pow_le_pow_left₀ hx.1 hx.2 n
    _ = B ^ (i * n) * T ^ (j * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem IsMonomialBounded.right_pow (hT : 2 ≤ T) (a : ℕ) : IsMonomialBounded B T (T ^ a) 0 a :=
  ⟨pow_nonneg (by linarith) a, by simp⟩

theorem IsMonomialBounded.base_proof (hB : 1 ≤ B) : IsMonomialBounded B T B 1 0 := ⟨by linarith, by simp⟩

theorem IsMonomialBounded.small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ T) : IsMonomialBounded B T x 0 1 :=
  ⟨h0, by simpa using h⟩

theorem IsMonomialBounded.of_le2 {x y : ℝ} {i j : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : IsMonomialBounded B T y i j) :
    IsMonomialBounded B T x i j :=
  ⟨h0, h.trans hy.2⟩

theorem IsMonomialBounded.log2 {x : ℝ} {i j : ℕ} (h1 : 1 ≤ x) (hx : IsMonomialBounded B T x i j) :
    IsMonomialBounded B T (Real.log x) i j :=
  hx.of_le2 (Real.log_nonneg h1) ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem IsMonomialBounded.div_inv (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : IsMonomialBounded B T x i j)
    (hy : IsMonomialBounded B T y k l) : IsMonomialBounded B T (x / y⁻¹) (i + k) (j + l) := by
  rw [div_inv_eq_mul]
  exact hx.mul hB hT hy

theorem IsMonomialBounded.div_inv_pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ}
    (hx : IsMonomialBounded B T x i j) (hy : IsMonomialBounded B T y k l) (n : ℕ) :
    IsMonomialBounded B T (x / y⁻¹ ^ n) (i + k * n) (j + l * n) := by
  rw [inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hy.pow hB hT n)

theorem IsMonomialBounded.div_inv_div_pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x y z : ℝ} {i j k l : ℕ}
    (hx : IsMonomialBounded B T x i j) (hyz : IsMonomialBounded B T (y * z) k l) (n : ℕ) :
    IsMonomialBounded B T (x / (y⁻¹ / z) ^ n) (i + k * n) (j + l * n) := by
  rw [div_eq_mul_inv y⁻¹, ← mul_inv, inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hyz.pow hB hT n)

theorem IsMonomialBounded.le_mul_pow_of_exponents_le (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : IsMonomialBounded B T x i j) {c' : ℕ}
    (hi : i ≤ c') (hj : j ≤ c') : x ≤ (B * T) ^ c' := by
  rw [mul_pow]
  exact (hx.mono hB hT hi hj).2

theorem IsMonomialBounded.le_mul_pow_of_left_le_one (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : IsMonomialBounded B T x i j) {m : ℕ}
    (hi : i ≤ 1) (hj : j ≤ m) : x ≤ B * T ^ m := by
  simpa using (hx.mono hB hT hi hj).2

theorem one_le_div_inv {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x / y⁻¹ := by
  rw [div_inv_eq_mul]
  exact one_le_mul_of_one_le_of_one_le hx hy

theorem div_scaled_bounds {x y N : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) (hN : 1 ≤ N) :
    1 ≤ x / (31 * y⁻¹ / N) ∧ x / (31 * y⁻¹ / N) ≤ x * (N * y) := by
  have e : x / (31 * y⁻¹ / N) = x * (N * y) / 31 := by
    rw [div_div_eq_mul_div, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h1 : 31 ≤ N * y := by nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0:ℝ) ≤ y)]
  have h2 : 31 ≤ x * (N * y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ N * y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem div_thirtyone_bounds {x y : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) :
    1 ≤ x / (31 * y⁻¹) ∧ x / (31 * y⁻¹) ≤ x * y := by
  have e : x / (31 * y⁻¹) = x * y / 31 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h2 : 31 ≤ x * y := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem inv_pow_le_millionth {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (T ^ k)⁻¹ ≤ 1 / 10 ^ 6 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc (10:ℝ) ^ 6 = 100 ^ 3 := by norm_num
    _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk

theorem absPowBound_height_term {d supportedSet : ℝ} {c cH : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ supportedSet)
    (hOneLeConstMulT : supportedSet ≤ T) :
    IsMonomialBounded B T (B * T ^ cH + supportedSet * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      1 (2 * cH + c + 20) := by
  have hTwoLeT : (2:ℝ) ≤ T := by linarith
  have hOneLeT5 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ hOneLeT5
  have hOneLePow15 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ hOneLeT5
  have h2 : IsMonomialBounded B T 2 0 1 := IsMonomialBounded.small (by norm_num) hTwoLeT
  have hP2 := (IsMonomialBounded.right_pow (B := B) hTwoLeT cH).add hB hTwoLeT h2
  have hExpNonneg3 : IsMonomialBounded B T supportedSet 0 1 := IsMonomialBounded.small (by linarith) hOneLeConstMulT
  have hProductEstimate := (h2.mul hB hTwoLeT hP2).div_inv hB hTwoLeT (IsMonomialBounded.right_pow hTwoLeT (c + 10))
  have h1 : (1:ℝ) ≤ 2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹ := one_le_div_inv (by linarith) hOneLePow15
  exact (((IsMonomialBounded.base_proof hB).mul hB hTwoLeT (IsMonomialBounded.right_pow hTwoLeT cH)).add hB hTwoLeT
    ((hExpNonneg3.mul hB hTwoLeT hP2).mul hB hTwoLeT (hProductEstimate.log2 h1))).mono hB hTwoLeT (by omega) (by omega)

theorem error_budget_le_tenth {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (hNPos7 : 0 ≤ N)
    (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧
      3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ := by
  have hTPos4 : (0:ℝ) < T := by linarith
  have hOneLeT5 : (1:ℝ) ≤ T := by linarith
  have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹) := by
    rw [show c + 10 = c + (2 + 8) by omega, pow_add, pow_add, mul_inv, mul_inv]
  have ha0 : 0 ≤ (T ^ c)⁻¹ := inv_nonneg.2 (pow_nonneg hTPos4.le _)
  have hInvTPowLeHundredth : (T ^ c)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hT.trans (le_self_pow₀ hOneLeT5 (by omega)))
  have hNInvTSqLeOne : N * (T ^ 2)⁻¹ ≤ 1 := by
    calc N * (T ^ 2)⁻¹ ≤ T ^ 2 * (T ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hN (inv_nonneg.2 (pow_nonneg hTPos4.le _))
      _ = 1 := mul_inv_cancel₀ (pow_pos hTPos4 2).ne'
  have hNInvSqNonneg : 0 ≤ N * (T ^ 2)⁻¹ := mul_nonneg hNPos7 (inv_nonneg.2 (pow_nonneg hTPos4.le _))
  have hq : (T ^ 8)⁻¹ ≤ 1 / 10 ^ 6 := inv_pow_le_millionth hT (by norm_num)
  have hQNonneg2 : 0 ≤ (T ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hTPos4.le _)
  have hProductSqBound : N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hNInvTSqLeOne hq hQNonneg2 zero_le_one
  have hNInvPowProdNonneg : 0 ≤ N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ := mul_nonneg hNInvSqNonneg hQNonneg2
  rw [hsplit]
  constructor
  · have e : N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        31 * ((T ^ c)⁻¹ * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    nlinarith [mul_le_mul hInvTPowLeHundredth hProductSqBound hNInvPowProdNonneg (by norm_num : (0:ℝ) ≤ 1 / 100)]
  · have e : 3600 * N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    calc (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) ≤ (T ^ c)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
      _ = (T ^ c)⁻¹ := mul_one _

end ZetaTheory.RealizationSystem.ParameterBudget

namespace ZetaTheory.RealizationSystem.AbsPowBoundLemmas

open ZetaTheory.RealizationSystem.ParameterBudget

theorem scale_parameter_bounds {T B Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (hCLe14 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    (T ^ c)⁻¹ ≤ 1 / T ∧ (T ^ c'')⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 ∧ (B * T ^ c'' / (T ^ c)⁻¹) ^ 20 ≤ Λ ∧
      T ≤ B * T ^ c'' ∧ (T ^ c'')⁻¹ ≤ (T ^ (4 * (c + 10) + 4))⁻¹ := by
  have hTwoLeT : (2:ℝ) ≤ T := by linarith
  have hOneLeT5 : (1:ℝ) ≤ T := by linarith
  have hTPos4 : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ hTPos4 (le_self_pow₀ hOneLeT5 (by omega))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (pow_pos (mul_pos (pow_pos hTPos4 _) hTPos4) 4) ?_
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ hOneLeT5 (by omega)
  · have h := (((IsMonomialBounded.base_proof (T := T) hB).mul hB hTwoLeT (IsMonomialBounded.right_pow hTwoLeT c'')).div_inv hB hTwoLeT
      (IsMonomialBounded.right_pow hTwoLeT c)).pow hB hTwoLeT 20
    exact (h.le_mul_pow_of_exponents_le hB hTwoLeT (by omega) (by omega)).trans hΛ
  · exact (IsMonomialBounded.small (B := B) hTPos4.le le_rfl).le_mul_pow_of_left_le_one hB hTwoLeT (by omega) (by omega)
  · exact inv_anti₀ (pow_pos hTPos4 _) (pow_le_pow_right₀ hOneLeT5 (by omega))

theorem degree_volume_le_Lambda {T B d supportedSet Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ supportedSet)
    (hOneLeConstMulT : supportedSet ≤ T) (hCLe14 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (T ^ cH + 2) * (B * T ^ cH + supportedSet * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))) /
      (T ^ (c + 10))⁻¹ ^ 3 ≤ Λ := by
  have hTwoLeT : (2:ℝ) ≤ T := by linarith
  have hI := absPowBound_height_term (c := c) (cH := cH) hT hB hd hdc hOneLeConstMulT
  have hd' : IsMonomialBounded B T d 0 1 := IsMonomialBounded.small (by linarith) (hdc.trans hOneLeConstMulT)
  have hEightBound4 : IsMonomialBounded B T 8 0 1 := IsMonomialBounded.small (by norm_num) (by linarith)
  have h2 : IsMonomialBounded B T 2 0 1 := IsMonomialBounded.small (by norm_num) hTwoLeT
  have hP2 := (IsMonomialBounded.right_pow (B := B) hTwoLeT cH).add hB hTwoLeT h2
  have h := (hd'.mul hB hTwoLeT ((hEightBound4.mul hB hTwoLeT hP2).mul hB hTwoLeT hI)).div_inv_pow hB hTwoLeT
    (IsMonomialBounded.right_pow hTwoLeT (c + 10)) 3
  exact (h.le_mul_pow_of_exponents_le hB hTwoLeT (by omega) (by omega)).trans hΛ

theorem scaled_degree_bounds {T B d supportedSet Λ : ℝ} {c cH c'' c' down2 : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hdn : (down2 : ℝ) = d)
    (hd : 1 ≤ d) (hdc : d ≤ supportedSet) (hOneLeConstMulT : supportedSet ≤ T) (hCLe14 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c')
    (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (down2 * (T ^ cH + 2)) * (down2 : ℝ) ^ 3 * (down2 * (B * T ^ cH) + supportedSet * down2 * (down2 * (T ^ cH + 2)) *
        Real.log (2 * (down2 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹))) / 1 ^ 3 ≤ Λ ∧
      2 * (down2 * (T ^ cH + 2)) ≤ B * T ^ c'' ∧
      down2 * (B * T ^ cH) + supportedSet * down2 * (down2 * (T ^ cH + 2)) * Real.log (2 * (down2 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹) ≤
        B * T ^ c'' ∧
      20 * down2 * (T ^ (c + 10))⁻¹ ≤ (T ^ c)⁻¹ / T ^ 2 := by
  have hTwoLeT : (2:ℝ) ≤ T := by linarith
  have hOneLeT5 : (1:ℝ) ≤ T := by linarith
  have hTPos4 : (0:ℝ) < T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ hOneLeT5
  have hOneLePow15 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ hOneLeT5
  have h2 : IsMonomialBounded B T 2 0 1 := IsMonomialBounded.small (by norm_num) hTwoLeT
  have hEightBound4 : IsMonomialBounded B T 8 0 1 := IsMonomialBounded.small (by norm_num) (by linarith)
  have hd' : IsMonomialBounded B T d 0 1 := IsMonomialBounded.small (by linarith) (hdc.trans hOneLeConstMulT)
  have hn : IsMonomialBounded B T (down2 : ℝ) 0 1 := IsMonomialBounded.small (Nat.cast_nonneg _) (by rw [hdn]; linarith)
  have hExpNonneg3 : IsMonomialBounded B T supportedSet 0 1 := IsMonomialBounded.small (by linarith) hOneLeConstMulT
  have hP2 := (IsMonomialBounded.right_pow (B := B) hTwoLeT cH).add hB hTwoLeT h2
  have hNProduct := hn.mul hB hTwoLeT hP2
  have h1 : (1:ℝ) ≤ 2 * (down2 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹ :=
    one_le_div_inv (by rw [hdn]; nlinarith) hOneLePow15
  have hIndexJ := (hn.mul hB hTwoLeT ((IsMonomialBounded.base_proof hB).mul hB hTwoLeT (IsMonomialBounded.right_pow hTwoLeT cH))).add hB hTwoLeT
    (((hExpNonneg3.mul hB hTwoLeT hn).mul hB hTwoLeT hNProduct).mul hB hTwoLeT
      (((h2.mul hB hTwoLeT hNProduct).div_inv hB hTwoLeT (IsMonomialBounded.right_pow hTwoLeT (c + 10))).log2 h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_pow, div_one]
    exact ((hd'.mul hB hTwoLeT (((hEightBound4.mul hB hTwoLeT hNProduct).mul hB hTwoLeT (hn.pow hB hTwoLeT 3)).mul hB hTwoLeT hIndexJ)).le_mul_pow_of_exponents_le
      hB hTwoLeT (by omega) (by omega)).trans hΛ
  · exact (h2.mul hB hTwoLeT hNProduct).le_mul_pow_of_left_le_one hB hTwoLeT (by omega) (by omega)
  · exact hIndexJ.le_mul_pow_of_left_le_one hB hTwoLeT (by omega) (by omega)
  · have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)) := by
      rw [show c + 10 = c + (2 + (1 + 7)) by omega, pow_add, pow_add, pow_add, pow_one, mul_inv, mul_inv,
        mul_inv]
    rw [hsplit, div_eq_mul_inv]
    have ha : 0 ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg hTPos4.le _)) (inv_nonneg.2 (pow_nonneg hTPos4.le _))
    have hdt : (down2 : ℝ) * T⁻¹ ≤ 1 := by
      calc (down2 : ℝ) * T⁻¹ ≤ T * T⁻¹ :=
            mul_le_mul_of_nonneg_right (by rw [hdn]; linarith) (inv_nonneg.2 hTPos4.le)
        _ = 1 := mul_inv_cancel₀ hTPos4.ne'
    have hq : (T ^ 7)⁻¹ ≤ 1 / 10 ^ 6 := inv_pow_le_millionth hT (by norm_num)
    have hQNonneg2 : 0 ≤ (T ^ 7)⁻¹ := inv_nonneg.2 (pow_nonneg hTPos4.le _)
    have hProductSqBound : (down2 : ℝ) * T⁻¹ * (T ^ 7)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hdt hq hQNonneg2 zero_le_one
    calc 20 * (down2 : ℝ) * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)))
        = (T ^ c)⁻¹ * (T ^ 2)⁻¹ * (20 * ((down2 : ℝ) * T⁻¹ * (T ^ 7)⁻¹)) := by ring
      _ ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = (T ^ c)⁻¹ * (T ^ 2)⁻¹ := mul_one _

theorem error_budget_bound_variant {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (hNPos7 : 0 ≤ N) (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧ 3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ :=
  error_budget_le_tenth hT hc hNPos7 hN

theorem parameters_satisfy_budget {T B d supportedSet Λ N : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hdc : d ≤ supportedSet) (hOneLeConstMulT : supportedSet ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ T ^ 2) (hCLe14 : 2 * cH + 5 * c + 50 ≤ c'')
    (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    GoodPointAssembly3.budgetCondition d supportedSet N (2 * (T ^ cH + 2))
      (B * T ^ cH + supportedSet * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      (31 * (T ^ (c + 10))⁻¹) (T ^ c)⁻¹ (B * T ^ c'') Λ := by
  have hTwoLeT : (2:ℝ) ≤ T := by linarith
  have hOneLeT5 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ hOneLeT5
  have hE : (31:ℝ) ≤ T ^ (c + 10) := by
    have : T ≤ T ^ (c + 10) := le_self_pow₀ hOneLeT5 (by omega)
    linarith
  have hI := absPowBound_height_term (c := c) (cH := cH) hT hB hd hdc hOneLeConstMulT
  have h2 : IsMonomialBounded B T 2 0 1 := IsMonomialBounded.small (by norm_num) hTwoLeT
  have h4 : IsMonomialBounded B T 4 0 1 := IsMonomialBounded.small (by norm_num) (by linarith)
  have hEightBound4 : IsMonomialBounded B T 8 0 1 := IsMonomialBounded.small (by norm_num) (by linarith)
  have hd' : IsMonomialBounded B T d 0 1 := IsMonomialBounded.small (by linarith) (hdc.trans hOneLeConstMulT)
  have hExpNonneg3 : IsMonomialBounded B T supportedSet 0 1 := IsMonomialBounded.small (by linarith) hOneLeConstMulT
  have hN' : IsMonomialBounded B T N 0 2 := (IsMonomialBounded.right_pow hTwoLeT 2).of_le2 (by linarith) hN
  have hP2 := (IsMonomialBounded.right_pow (B := B) hTwoLeT cH).add hB hTwoLeT h2
  have hA := hN'.mul hB hTwoLeT ((h2.mul hB hTwoLeT hP2).add hB hTwoLeT h2)
  have hA1 : (1:ℝ) ≤ N * (2 * (T ^ cH + 2) + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have hDoubleProductEstimate := div_scaled_bounds (x := 2 * (N * (2 * (T ^ cH + 2) + 2))) (by linarith) hE hN1
  have hCombinedProductEstimate := (((h2.mul hB hTwoLeT hA).mul hB hTwoLeT (hN'.mul hB hTwoLeT (IsMonomialBounded.right_pow hTwoLeT (c + 10)))).of_le2
    (by linarith [hDoubleProductEstimate.1]) hDoubleProductEstimate.2).log2 hDoubleProductEstimate.1
  have hIndexJ := (hN'.mul hB hTwoLeT hI).add hB hTwoLeT (((hExpNonneg3.mul hB hTwoLeT hN').mul hB hTwoLeT hA).mul hB hTwoLeT hCombinedProductEstimate)
  have hA2 := hN'.mul hB hTwoLeT ((h2.mul hB hTwoLeT hA).add hB hTwoLeT h2)
  have hOneLeNestedProduct : (1:ℝ) ≤ N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2) :=
    one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have hNestedProductEstimate := div_thirtyone_bounds (x := 2 * (N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2))) (by linarith) hE
  have hL2 := (((h2.mul hB hTwoLeT hA2).mul hB hTwoLeT (IsMonomialBounded.right_pow hTwoLeT (c + 10))).of_le2
    (by linarith [hNestedProductEstimate.1]) hNestedProductEstimate.2).log2 hNestedProductEstimate.1
  have hK := (hN'.mul hB hTwoLeT hIndexJ).add hB hTwoLeT (((hExpNonneg3.mul hB hTwoLeT hN').mul hB hTwoLeT hA2).mul hB hTwoLeT hL2)
  unfold GoodPointAssembly3.budgetCondition
  refine ⟨hIndexJ.1, ?_, ?_, ?_, ?_⟩
  · exact ((hd'.mul hB hTwoLeT (((hEightBound4.mul hB hTwoLeT hA).mul hB hTwoLeT (hN'.pow hB hTwoLeT 3)).mul hB hTwoLeT hIndexJ)).div_inv_div_pow
      hB hTwoLeT ((IsMonomialBounded.right_pow hTwoLeT c).mul hB hTwoLeT (h4.mul hB hTwoLeT hN')) 3).le_mul_pow_of_exponents_le hB hTwoLeT (by omega) (by omega)
      |>.trans hΛ
  · exact ((hd'.mul hB hTwoLeT (((hEightBound4.mul hB hTwoLeT hA2).mul hB hTwoLeT (hN'.pow hB hTwoLeT 3)).mul hB hTwoLeT hK)).div_inv_div_pow
      hB hTwoLeT ((IsMonomialBounded.right_pow hTwoLeT c).mul hB hTwoLeT h4) 3).le_mul_pow_of_exponents_le hB hTwoLeT (by omega) (by omega) |>.trans hΛ
  · exact (h2.mul hB hTwoLeT hA2).le_mul_pow_of_left_le_one hB hTwoLeT (by omega) (by omega)
  · exact hK.le_mul_pow_of_left_le_one hB hTwoLeT (by omega) (by omega)

end ZetaTheory.RealizationSystem.AbsPowBoundLemmas
