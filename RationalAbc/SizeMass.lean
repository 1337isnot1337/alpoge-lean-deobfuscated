import RationalAbc.SizeWindow

/-!
# Mass estimates for the geometric levels

A level with endpoints x and ρx contributes x² log ρ to the first mass.
Compare the sum to the integral from θL to L. At θ = 1/2 the main term
is 3L²/8. Even after rounding L up and allowing for the mesh error, the
two masses fit between one third and two fifths of the rounded square.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

section Geometric

-- Project 11 · P.M83340 · lines 12–26
theorem geometric_log_sum {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have low : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have high : ρ - 1 ≤ ρ * Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos : 0 ≤ a * ρ ^ K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]

-- Project 11 · P.M83340 · lines 33–111
variable {θ η L : ℝ}

theorem levelRatio_bounds (hη : 0 < η) (hη_small : η < 1 / 4) : 1 < levelRatio η ∧ levelRatio η ≤ 1 + η ∧ η / 2 ≤ logRatio η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem levelLo_at (hη_small : η < 1 / 4) (k : ℕ) : levelLo η (levelAt θ η L k) = θ * L * levelRatio η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem levelHi_at (k : ℕ) : levelHi η (levelAt θ η L k) = θ * L * levelRatio η ^ (k + 1) := by
  rw [levelHi, levelAt, pow_succ, ← mul_assoc, levelRatio]
  ring

theorem levelAt_strictMono (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (hη_small : η < 1 / 4) (hL : 0 < L) :
    StrictMono (levelAt θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (levelRatio_bounds hη hη_small).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

/-- How close the last endpoint comes to L, and how many intervals fit. -/
theorem endpoint_and_count (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hη_small : η < 1 / 4) :
    θ * levelRatio η ^ levelCount θ η ≤ 1 ∧ 1 - η ≤ θ * levelRatio η ^ levelCount θ η ∧ (levelCount θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := levelRatio_bounds hη hη_small
  have hθ : 0 < θ := by linarith
  have hw : 0 < logRatio η := by linarith
  have log_inv_nonneg : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have log_inv_le_one : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (levelCount θ η : ℝ) ≤ Real.log θ⁻¹ / logRatio η := Nat.floor_le (div_nonneg log_inv_nonneg hw.le)
  have above : Real.log θ⁻¹ / logRatio η < (levelCount θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (levelRatio η ^ k) = k * logRatio η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * levelRatio η ^ levelCount θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * levelRatio η ^ levelCount θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (levelCount θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hη_small : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη hη_small hL

theorem level_bounds : ∀ l ∈ levels θ η L, L / 2 ≤ l ∧ levelHi η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (levelRatio_bounds hη hη_small).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [levelAt, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [levelHi_at]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (endpoint_and_count h0 h1 hη hη_small).1 hL.le]

omit h1 in
theorem levels_disjoint : ∀ l ∈ levels θ η L, ∀ l' ∈ levels θ η L, l < l' → levelHi η l ≤ levelLo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [levelHi_at, levelLo_at hη_small]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (levelRatio_bounds hη hη_small).1.le
    ((levelAt_strictMono h0 hη hη_small hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem card_levels_le : ((levels θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (endpoint_and_count h0 h1 hη hη_small).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem sum_levelLo (f : ℝ → ℝ) :
    ∑ l ∈ levels θ η L, f (levelLo η l) = ∑ k ∈ Finset.range (levelCount θ η), f (θ * L * levelRatio η ^ k) := by
  rw [levels, Finset.sum_image (levelAt_strictMono h0 hη hη_small hL).injective.injOn]
  simp only [levelLo_at hη_small]

-- Project 11 · P.M83340 · lines 113–126
theorem linear_mass_estimate : |∑ l ∈ levels θ η L, levelLo η l * logRatio η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := levelRatio_bounds hη hη_small
  obtain ⟨c₁, c₂, -⟩ := endpoint_and_count h0 h1 hη hη_small
  obtain ⟨s₁, s₂⟩ := geometric_log_sum (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (levelCount θ η)
  rw [sum_levelLo h0 hη hη_small hL (· * logRatio η)]
  change |∑ k ∈ _, _ * Real.log (levelRatio η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (levelCount θ η), θ * L * levelRatio η ^ k * Real.log (levelRatio η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have mesh_error : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

-- Project 11 · P.M83340 · lines 128–154
/-- Double the logarithmic step to sum squares instead of first powers. -/
theorem quadratic_mass_estimate :
    |∑ l ∈ levels θ η L, levelLo η l ^ 2 * logRatio η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := levelRatio_bounds hη hη_small
  obtain ⟨c₁, c₂, -⟩ := endpoint_and_count h0 h1 hη hη_small
  obtain ⟨s₁, s₂⟩ := geometric_log_sum (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (levelCount θ η)
  rw [sum_levelLo h0 hη hη_small hL (· ^ 2 * logRatio η)]
  set S := ∑ k ∈ Finset.range (levelCount θ η), (θ * L * levelRatio η ^ k) ^ 2 * logRatio η
  have doubled_sum : ∑ k ∈ Finset.range (levelCount θ η), (θ * L) ^ 2 * (levelRatio η ^ 2) ^ k * Real.log (levelRatio η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (levelRatio η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (levelRatio η ^ 2) ^ levelCount θ η = (θ * levelRatio η ^ levelCount θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [doubled_sum, last] at s₁ s₂
  set u := θ * levelRatio η ^ levelCount θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : levelRatio η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have mesh_error : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have error_nonneg : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end Geometric

-- Project 11 · P.M36592 · lines 14–45
section Windows
variable {η x : ℝ}

theorem levelLo_pos (hη : η < 1 / 4) (hx : 0 < x) : 0 < levelLo η x := mul_pos hx (by linarith)

theorem levelLo_le_levelHi (hη : 0 < η) (hx : 0 < x) : levelLo η x ≤ levelHi η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem logRatio_nonneg (hη : 0 < η) (hη_small : η < 1 / 4) : 0 ≤ logRatio η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem exp_logRatio_le (hη : 0 < η) (hη_small : η < 1 / 4) : Real.exp (logRatio η) ≤ 1 + η := by
  rw [logRatio, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem logRatio_le_one (hη : 0 < η) (hη_small : η < 1 / 4) : logRatio η ≤ 1 := by
  linarith [Real.add_one_le_exp (logRatio η), exp_logRatio_le hη hη_small]

theorem width_le (hη : 0 < η) (hη_small : η < 1 / 4) (hx : 0 < x) :
    levelHi η x - levelLo η x ≤ (1 + η) * levelLo η x * logRatio η := by
  have hl := levelLo_pos hη_small hx
  have hw := logRatio_nonneg hη hη_small
  have ratio : levelHi η x = levelLo η x * Real.exp (logRatio η) := by
    rw [logRatio, Real.exp_log (div_pos (by linarith) (by linarith)), levelLo, levelHi, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (logRatio η) - 1 ≤ Real.exp (logRatio η) * logRatio η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-logRatio η)) (Real.exp_pos (logRatio η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (exp_logRatio_le hη hη_small) hw
  rw [ratio]
  nlinarith
end Windows

-- Project 11 · P.M06879 · lines 14–49
section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (hη_small : η < 1 / 4)
include hη hη_small

theorem logRatio_le : logRatio η ≤ η := by linarith [Real.add_one_le_exp (logRatio η), exp_logRatio_le hη hη_small]

theorem le_width (hx : 0 < x) : levelLo η x * logRatio η ≤ levelHi η x - levelLo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (levelLo_pos hη_small hx).le).trans_eq ?_
  rw [levelLo, levelHi, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem levelHi_le (hx : 0 < x) : levelHi η x ≤ (1 + η) * levelLo η x := by
  rw [levelLo, levelHi, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem linear_comparison (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, levelLo η l * logRatio η ≤ exactLinearMass η Λ ∧ exactLinearMass η Λ ≤ (1 + η) * ∑ l ∈ Λ, levelLo η l * logRatio η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => le_width hη hη_small (hΛ l hl),
    Finset.sum_le_sum fun l hl => (width_le hη hη_small (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

/-- On each interval compare ∫ x dx to the squared left endpoint times the log ratio. -/
theorem quadratic_comparison (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, levelLo η l ^ 2 * logRatio η ≤ exactMass η Λ ∧ exactMass η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, levelLo η l ^ 2 * logRatio η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := levelLo_pos hη_small (hΛ l hl)
    have le := levelLo_le_levelHi hη (hΛ l hl)
    rw [show (levelHi η l ^ 2 - levelLo η l ^ 2) / 2 = (levelHi η l + levelLo η l) / 2 * (levelHi η l - levelLo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (le_width hη hη_small (hΛ l hl)) (mul_nonneg pos.le (logRatio_nonneg hη hη_small))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * levelLo η l by linarith [levelHi_le hη hη_small (hΛ l hl)])
      (width_le hη hη_small (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

-- Project 11 · P.M78325 · lines 9–12
theorem rounded_mass_factor {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have cubic_le : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

-- Project 11 · P.M78325 · lines 14–79
theorem mass_bounds (A : ArithmeticData) : MassBounds A := by
  intro n W
  have hB := W.bounds
  have ht_large : (20 : ℝ) ≤ W.t := by
    have h := hB.parameters.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have b_pos : 1 ≤ W.b := by have := hB.b_large; omega
  have hη : mesh W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have mesh_pos : 0 < mesh W.t := by rw [hη]; positivity
  have mesh_mul_sq : mesh W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have sq_large : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have mesh_le : mesh W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left sq_large mesh_pos.le]
  have mesh_small : mesh W.t < 1 / 4 := by linarith
  have scale_large : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) b_pos
    rw [pow_one] at this
    linarith
  have scale_pos : 0 < W.t ^ W.b := by linarith
  have hs := quadratic_mass_estimate (θ := 1 / 2) (η := mesh W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    mesh_pos mesh_small scale_pos
  have hmem := level_bounds (θ := 1 / 2) (η := mesh W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    mesh_pos mesh_small scale_pos
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := quadratic_comparison mesh_pos mesh_small hΛ
  have hk : quadraticMass W.t W.Λ = ∑ l ∈ levels (1 / 2) (mesh W.t) (W.t ^ W.b),
      levelLo (mesh W.t) l ^ 2 * logRatio (mesh W.t) := rfl
  have exact_sum : exactMass (mesh W.t) W.Λ = exactMass (mesh W.t)
      (levels (1 / 2) (mesh W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : quadraticMass W.t W.Λ ≤ exactMass (mesh W.t) W.Λ ∧
      exactMass (mesh W.t) W.Λ ≤ (1 + mesh W.t) ^ 2 * quadraticMass W.t W.Λ := hX
  have rounded_lower : W.t ^ W.b ≤ ((ceilingScale W.b W.t : ℕ) : ℝ) := le_ceilingScale
  have rounded_upper : ((ceilingScale W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one scale_pos.le
  set L := W.t ^ W.b with hL
  set K := quadraticMass W.t W.Λ with hK
  set X := exactMass (mesh W.t) W.Λ with X_def
  set η := mesh W.t with eta_def
  set lam := ((ceilingScale W.b W.t : ℕ) : ℝ) with hceil
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have error_le : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have K_lower : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have K_upper : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have lam_nonneg : 0 ≤ lam := by positivity
  have lam_sq_le : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have mesh_factor : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right mesh_factor K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left K_upper (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (rounded_mass_factor mesh_pos.le mesh_le) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul rounded_lower rounded_lower scale_pos.le lam_nonneg
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end RationalAbcReading.Preliminary
