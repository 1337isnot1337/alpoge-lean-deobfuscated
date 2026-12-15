/- Reading edition
Proves elementary power, product, exponential, and logarithmic comparison inequalities and
constructs a monotone dyadic sequence of integer moduli satisfying prescribed growth and
logarithmic upper bounds.
-/

module
public import Mathlib
public import P.ZeroEstimates.M.MonotoneDyadicEnvelope

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ParameterBounds5

theorem rpow_neg_div_le_inv_pow {T : ℝ} (hOneLeT5 : 1 ≤ T) {lowExponent degree14 maxExponent : ℕ} (hd : 1 ≤ degree14) (h : lowExponent * (3 * degree14) ≤ maxExponent) :
    T ^ (-((maxExponent : ℝ) / (3 * (degree14 : ℝ)))) ≤ (T ^ lowExponent)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hOneLeT5
  have hOneLeD : (1 : ℝ) ≤ degree14 := by exact_mod_cast hd
  rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]
  have h' : ((lowExponent * (3 * degree14) : ℕ) : ℝ) ≤ (maxExponent : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem pow_le_of_inv_pow_mul_div_le {T C Y Λ : ℝ} {a z A : ℕ} (hOneLeT5 : 1 ≤ T) (hCLower5 : 0 < C) (hCLeT4 : C ≤ T)
    (hA : a + z + 1 ≤ A) (hY : T ^ A ≤ Y) (hΛ : (T ^ z)⁻¹ * Y / C ≤ Λ) : T ^ a ≤ Λ := by
  have hTPos4 : 0 < T := by linarith
  have hb : 0 < T ^ z := pow_pos hTPos4 z
  have h1 : T ^ a * T ^ z * T ≤ Y := by
    rw [← pow_add, ← pow_succ]; exact (pow_le_pow_right₀ hOneLeT5 hA).trans hY
  have h2 : T ^ a * T ≤ (T ^ z)⁻¹ * Y := by
    rw [le_inv_mul_iff₀ hb]
    calc T ^ z * (T ^ a * T) = T ^ a * T ^ z * T := by ring
      _ ≤ Y := h1
  have h3 : T ^ a * C ≤ T ^ a * T := mul_le_mul_of_nonneg_left hCLeT4 (pow_pos hTPos4 a).le
  have h4 : T ^ a ≤ (T ^ z)⁻¹ * Y / C := by rw [le_div_iff₀ hCLower5]; linarith
  exact h4.trans hΛ

theorem products_and_exp_le_of_pow_le {T Y N : ℝ} {W m : ℕ} (hOneLeT5 : 1 ≤ T) (hY : 1 ≤ Y)
    (hN : (2 * Y * T ^ W) ^ (2 * m + 2) ≤ N) :
    (∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → 2 * Y * V ≤ N) ∧ ∀ x : ℝ, x ≤ m → Real.exp x ≤ N := by
  have hOneLeTPow : 1 ≤ T ^ W := one_le_pow₀ hOneLeT5
  have hOneLeTwoY : (1 : ℝ) ≤ 2 * Y := by linarith
  have hsplit : (2 * Y * T ^ W) ^ (2 * m + 2) = (2 * Y) ^ (2 * m + 2) * (T ^ W) ^ (2 * m + 2) :=
    mul_pow _ _ _
  have hVBound : ∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N :=
    fun V hV0 hV => le_trans (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_right₀ hOneLeTwoY (by omega)) hV hV0 (by positivity)) hN
  refine ⟨hVBound, fun V hV0 hV => hVBound V hV0 (hV.trans (le_self_pow₀ hOneLeTPow (by omega))),
    fun V hV0 hV => ?_, fun x hx => ?_⟩
  · refine le_trans ?_ hN
    rw [hsplit]
    exact mul_le_mul (le_self_pow₀ hOneLeTwoY (by omega)) (hV.trans (le_self_pow₀ hOneLeTPow (by omega))) hV0
      (by positivity)
  · have h2 : (2 : ℝ) ≤ 2 * Y * T ^ W := by nlinarith
    refine le_trans ?_ hN
    calc Real.exp x ≤ Real.exp m := Real.exp_le_exp.2 hx
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _

theorem log_dyadic_mul_le {m0 v q T r ℓ : ℝ} {k a : ℕ} (hm0 : 1 ≤ m0) (hVPos2 : 0 < v) (hWitness : v ≤ 2 * T ^ a)
    (hk : (2 : ℝ) ^ k ≤ 4 * (T ^ a * q ^ r)) (hq : 0 < q) (hTPos4 : 0 < T)
    (hTPowBound4 : Real.log (8 * m0) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    Real.log (m0 * 2 ^ k * v) ≤ r * Real.log q + (2 * a + 3) * ℓ := by
  have hrp : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  have hpos : 0 < m0 * 2 ^ k * v := mul_pos (mul_pos (by linarith) (by positivity)) hVPos2
  have hEightM0Ne : (8 * m0 : ℝ) ≠ 0 := (mul_pos (by norm_num) (by linarith)).ne'
  have hle : m0 * 2 ^ k * v ≤ 8 * m0 * T ^ (2 * a) * q ^ r := by
    calc m0 * 2 ^ k * v ≤ m0 * (4 * (T ^ a * q ^ r)) * (2 * T ^ a) := by
          have hM0Nonneg : 0 ≤ m0 := by linarith
          gcongr
      _ = _ := by ring
  have hR : Real.log (8 * m0 * T ^ (2 * a) * q ^ r) =
      Real.log (8 * m0) + (2 * a) * Real.log T + r * Real.log q := by
    rw [Real.log_mul (mul_ne_zero hEightM0Ne (pow_pos hTPos4 _).ne') hrp.ne', Real.log_mul hEightM0Ne (pow_pos hTPos4 _).ne',
      Real.log_pow, Real.log_rpow hq]
    push_cast; ring
  have hLogLe := (Real.log_le_log hpos hle).trans_eq hR
  have hEllNonneg : 0 ≤ ℓ := (Real.log_nonneg (by linarith)).trans hTPowBound4
  have hLogTLe : (2 * a : ℝ) * Real.log T ≤ (2 * a) * ℓ := mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

theorem log_mul_le_mul_sq {N A Z X ℓ m : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (hDataZ : 0 < Z) (hX : 1 ≤ X)
    (hNX : N ≤ 4 * Z * X) (hLogFourZLe : Real.log (4 * Z) ≤ ℓ) (hLogXBound2 : Real.log X ≤ (2 * m + 2) * ℓ)
    (hALe5 : Real.log A ≤ (2 * m + 1) * ℓ + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) (hm : 1 ≤ m) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  rw [Real.log_mul hN.ne' hA.ne']
  have h1 : Real.log N ≤ Real.log (4 * Z) + Real.log X := by
    rw [← Real.log_mul (mul_pos (by norm_num) hDataZ).ne' (by linarith : (0 : ℝ) < X).ne']
    exact Real.log_le_log hN hNX
  have h5 : 4 * m + 2 * a + 7 ≤ m * ℓ := by
    have := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ m)
    have ha : (0 : ℝ) ≤ a := by positivity
    nlinarith
  have hMulLe := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ ℓ)
  nlinarith

theorem sq_scale_bounds {m q : ℝ} {B : ℕ} (hm : 4 ≤ m) (hOneLeQ4 : 1 ≤ q) (hq : q ≤ m ^ (2 * B)) :
    m ^ 4 ≤ (q * m ^ 2) ^ 2 ∧ 4 * (q * m ^ 2) ^ 2 ≤ m ^ (4 * B + 5) := by
  have hm0 : 0 ≤ m := by linarith
  have hqm : 0 ≤ q * m ^ 2 := mul_nonneg (by linarith) (by positivity)
  constructor
  · have h1 : m ^ 2 ≤ q * m ^ 2 := le_mul_of_one_le_left (by positivity) hOneLeQ4
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  · have h1 : q * m ^ 2 ≤ m ^ (2 * B + 2) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hq (by positivity)
    have h2 := pow_le_pow_left₀ hqm h1 2
    have h3 : (m ^ (2 * B + 2)) ^ 2 * m = m ^ (4 * B + 5) := by ring
    have h4 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (m ^ (2 * B + 2)) ^ 2)
    nlinarith

theorem poly_and_log_bounds_le {m T q E K : ℝ} {B c c' : ℕ} (hm : 200 ≤ m) (hQNonneg2 : 0 < q) (hq : q ≤ m ^ (2 * B))
    (hOneLeT5 : m ^ (c + 2 * B + 3) ≤ T) (hMPowLeT : m ^ (c' + 2 * B + 2) ≤ T)
    (hE : E ≤ 8 * m ^ (c + 2) * q) (hK : K ≤ 100 * m ^ (c' + 1) * Real.log q) : E ≤ T ∧ K ≤ T := by
  have hm0 : 0 < m := by linarith
  constructor
  · have h1 : 8 * m ^ (c + 2) * q ≤ 8 * m ^ (c + 2) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ m) (pow_pos hm0 (c + 2 + 2 * B)).le
    have h3 : 8 * m ^ (c + 2) * m ^ (2 * B) = 8 * m ^ (c + 2 + 2 * B) := by ring
    have h4 : m * m ^ (c + 2 + 2 * B) = m ^ (c + 2 * B + 3) := by ring
    linarith
  · have hl : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hQNonneg2]
    have h1 : 100 * m ^ (c' + 1) * Real.log q ≤ 100 * m ^ (c' + 1) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left (hl.trans hq) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (100 : ℝ) ≤ m) (pow_pos hm0 (c' + 1 + 2 * B)).le
    have h3 : 100 * m ^ (c' + 1) * m ^ (2 * B) = 100 * m ^ (c' + 1 + 2 * B) := by ring
    have h4 : m * m ^ (c' + 1 + 2 * B) = m ^ (c' + 2 * B + 2) := by ring
    linarith

theorem four_mul_sq_le_pow_four {m : ℝ} (hm : 4 ≤ m) : 4 * m * m ≤ m ^ 4 := by
  have h1 : (4 : ℝ) ≤ m * m := by nlinarith
  nlinarith

theorem mul_sq_le_pow_three {m ℓ : ℝ} (hEllNonneg : 0 ≤ ℓ) (hℓ : ℓ ≤ m) : m * ℓ ^ 2 ≤ m ^ 3 := by
  have := pow_le_pow_left₀ hEllNonneg hℓ 2
  nlinarith

theorem le_of_linear_bound_of_pow_four_le {m ℓ x Z : ℝ} (hm : 4 ≤ m) (hℓ : ℓ ≤ m) (hx : x ≤ (2 * m + 2) * ℓ)
    (hDataZ : m ^ 4 ≤ Z) : x ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ 2 * m + 2)
  have h2 : (2 * m + 2) * m ≤ 4 * m * m := by nlinarith
  linarith [four_mul_sq_le_pow_four hm]

theorem scaled_error_le_mul_of_pow_le {m β E T : ℝ} {B c : ℕ} (hm : 4 ≤ m) (hβ : 0 ≤ β) (hENonneg : 0 ≤ E)
    (hE : E ≤ 2 * m ^ (2 * B)) (hT : m ^ (2 * B + c + 3) ≤ T) :
    2 * (m ^ 2 * (β * E * m ^ c)) ≤ β * T := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ 2 * (E * m ^ c) ≤ m ^ 2 * (2 * m ^ (2 * B) * m ^ c) := by gcongr
  have h2 : 2 * (m ^ 2 * (2 * m ^ (2 * B) * m ^ c)) = 4 * m ^ (2 * B + c + 2) := by ring
  have h3 := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 (2 * B + c + 2))
  have h4 : m * m ^ (2 * B + c + 2) = m ^ (2 * B + c + 3) := by ring
  have h5 : 2 * (m ^ 2 * (E * m ^ c)) ≤ T := by linarith
  calc 2 * (m ^ 2 * (β * E * m ^ c)) = β * (2 * (m ^ 2 * (E * m ^ c))) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left h5 hβ

theorem exists_dyadic_modulus_seq {T q ℓ d : ℝ} {a N₀ m₀ : ℕ} (hd : 1 ≤ d) (hOneLeT5 : 1 ≤ T) (hOneLeQ4 : 1 ≤ q) (hm₀ : 1 ≤ m₀)
    (hN₀ : 0 < N₀) (hTPowBound4 : Real.log (8 * (m₀ : ℝ)) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    ∃ (e : ℕ → ℕ) (v₁ : ℕ) (targetModulus : ℕ → ℕ), v₁ = ⌈T ^ a⌉₊ ∧ (∀ n : ℕ, targetModulus n = m₀ * N₀ * 2 ^ e n * v₁) ∧
      (∀ n : ℕ, 0 < targetModulus n) ∧ (∀ n : ℕ, T ^ a * q ^ (((n : ℝ) + 1) / d) ≤ 2 ^ e n) ∧ Monotone e ∧
      (∀ n : ℕ, Real.log ((m₀ : ℝ) * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q / d + (2 * a + 3) * ℓ) ∧
      (∀ n : ℕ, (N₀ : ℝ) ≤ targetModulus n) ∧ ∀ n : ℕ, (targetModulus n : ℝ) = N₀ * ((m₀ : ℝ) * 2 ^ e n * v₁) := by
  have hTPos4 : 0 < T := by linarith
  have hQNonneg2 : 0 < q := by linarith
  obtain ⟨e, hEProp, he⟩ := DyadicEnvelope.exists_monotone_dyadic_envelope (fun n => T ^ a * q ^ (((n : ℝ) + 1) / d))
    (fun n => one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeT5) (Real.one_le_rpow hOneLeQ4 (by positivity)))
    (fun i j h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOneLeQ4 (by gcongr))
      (pow_pos hTPos4 a).le)
  have hv1 : 1 ≤ ⌈T ^ a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (pow_pos hTPos4 a)).ne'
  have hCeilLe : (⌈T ^ a⌉₊ : ℝ) ≤ 2 * T ^ a := by
    have := Nat.ceil_lt_add_one (pow_pos hTPos4 a).le; linarith [one_le_pow₀ (n := a) hOneLeT5]
  have hOneLeM0 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hN : ∀ n, N₀ ≤ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊ := fun n =>
    calc N₀ = 1 * N₀ * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm₀ le_rfl) Nat.one_le_two_pow) hv1
  refine ⟨e, _, fun n => m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊, rfl, fun n => rfl,
    fun n => lt_of_lt_of_le hN₀ (hN n), fun n => (he n).1, hEProp, fun n => ?_,
    fun n => by exact_mod_cast hN n, fun n => by push_cast; ring⟩
  have h := log_dyadic_mul_le hOneLeM0 (by exact_mod_cast hv1) hCeilLe (he n).2 hQNonneg2 hTPos4 hTPowBound4 hT
  rw [div_mul_eq_mul_div] at h
  exact h

theorem doubled_pow_scale_bounds {T Y yExponent : ℝ} {W ceilYExponent : ℕ} (hT : 2 ≤ T) (hOneLeY4 : 1 ≤ Y) (hY : Y ≤ T ^ yExponent)
    (hBt : yExponent ≤ ceilYExponent) : 0 < 2 * Y * T ^ W ∧ 2 * Y * T ^ W ≤ T ^ (ceilYExponent + 1 + W) ∧ 2 * Y ≤ 2 * Y * T ^ W := by
  have hOneLeT5 : 1 ≤ T := by linarith
  have hOneLeTPow2 : 1 ≤ T ^ W := one_le_pow₀ hOneLeT5
  have hYLeTPow : Y ≤ T ^ ceilYExponent := by
    have h := Real.rpow_le_rpow_of_exponent_le hOneLeT5 hBt
    rw [Real.rpow_natCast] at h
    exact hY.trans h
  refine ⟨mul_pos (by linarith) (by positivity), ?_, le_mul_of_one_le_right (by linarith) hOneLeTPow2⟩
  calc 2 * Y * T ^ W ≤ T * T ^ ceilYExponent * T ^ W := by gcongr
    _ = T ^ (ceilYExponent + 1 + W) := by ring

theorem two_mul_le_of_cube_le {m x T : ℝ} (hm : 2 ≤ m) (hx : x ≤ m) (hT : m ^ 3 ≤ T) : 2 * m * x ≤ T := by
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ m * m)
  have h3 : m * m * m = m ^ 3 := by ring
  linarith

theorem log_prod_le_mul_sq {N A Z X ℓ m d lq M : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (hDataZ : 0 < Z) (hX : 1 ≤ X)
    (hd : 1 ≤ d) (hNX : N ≤ 4 * Z * X) (hFourZLe : 4 * Z ≤ M) (hM : Real.log M ≤ ℓ)
    (hLogXBound2 : Real.log X ≤ (2 * m + 2) * ℓ) (hLqNonneg : 0 ≤ lq) (hlq : lq ≤ ℓ) (hm : 1 ≤ m)
    (hALe5 : Real.log A ≤ (2 * m + 1) * lq / d + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  have h2 : Real.log (4 * Z) ≤ ℓ := (Real.log_le_log (by linarith) hFourZLe).trans hM
  have h4 : (2 * m + 1) * lq / d ≤ (2 * m + 1) * ℓ :=
    (div_le_self (mul_nonneg (by linarith) hLqNonneg) hd).trans (mul_le_mul_of_nonneg_left hlq (by linarith))
  exact log_mul_le_mul_sq hN hA hDataZ hX hNX h2 hLogXBound2 (by linarith) hℓ hm

end ZeroEstimates.Field.Quantitative2.ParameterBounds5
