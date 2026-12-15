/- Reading edition
Uses a telescoping sum inequality and an elementary logarithm difference bound to estimate
discrete Riemann sums of inverse-square, inverse-linear, and exponentially decaying
weights over uniform Δ-steps.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions

@[expose] public section

namespace ZetaTheory.TargetApprox

private lemma sum_le_of_le_sub_succ {g F : ℕ → ℝ} (h : ∀ r, g (r + 1) ≤ F r - F (r + 1)) (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), g r ≤ g 0 + F 0 - F R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have := h R
    linarith

private lemma div_add_le_log_sub_log {x Δ : ℝ} (hx : 0 < x) (hΔ : 0 ≤ Δ) :
    Δ / (x + Δ) ≤ Real.log (x + Δ) - Real.log x := by
  have hy : 0 < x + Δ := by linarith
  rw [← Real.log_div hy.ne' hx.ne']
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div] at h
  calc Δ / (x + Δ) = 1 - x / (x + Δ) := by
        rw [eq_sub_iff_add_eq, ← add_div, add_comm Δ x, div_self hy.ne']
    _ ≤ _ := h

private lemma log_add_sub_log_le_log_one_add_div {u0 Δ T : ℝ} (hu0 : 0 < u0) (hΔ : 0 < Δ) (R : ℕ) (hRT : (R : ℝ) * Δ ≤ T) :
    Real.log (u0 + R * Δ) - Real.log u0 ≤ Real.log (1 + T / u0) := by
  have hx : 0 < u0 + R * Δ := by positivity
  rw [← Real.log_div hx.ne' hu0.ne']
  refine Real.log_le_log (div_pos hx hu0) ?_
  rw [add_div, div_self hu0.ne']
  gcongr

theorem sum_inv_sq_step_le {u0 Δ : ℝ} (hu0 : 0 < u0) (hΔ : 0 < Δ) (R : ℕ) :
    ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 ≤ Δ + u0 := by
  cases R with
  | zero => simp; linarith
  | succ R =>
    have hStep17 : ∀ r : ℕ, Δ * (u0 / (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) ^ 2 ≤
        u0 ^ 2 / (u0 + (r : ℝ) * Δ) - u0 ^ 2 / (u0 + ((r + 1 : ℕ) : ℝ) * Δ) := by
      intro r
      have hx : 0 < u0 + (r : ℝ) * Δ := by positivity
      have hy : u0 + ((r + 1 : ℕ) : ℝ) * Δ = (u0 + (r : ℝ) * Δ) + Δ := by push_cast; ring
      rw [hy]
      have hxy : 0 < u0 + (r : ℝ) * Δ + Δ := by linarith
      have e : u0 ^ 2 / (u0 + (r : ℝ) * Δ) - u0 ^ 2 / (u0 + (r : ℝ) * Δ + Δ) -
          Δ * (u0 / (u0 + (r : ℝ) * Δ + Δ)) ^ 2 =
          u0 ^ 2 * Δ ^ 2 / ((u0 + (r : ℝ) * Δ) * (u0 + (r : ℝ) * Δ + Δ) ^ 2) := by
        field_simp
        ring
      have : 0 ≤ u0 ^ 2 * Δ ^ 2 / ((u0 + (r : ℝ) * Δ) * (u0 + (r : ℝ) * Δ + Δ) ^ 2) := by
        positivity
      linarith
    have key := sum_le_of_le_sub_succ (g := fun r : ℕ => Δ * (u0 / (u0 + r * Δ)) ^ 2)
      (F := fun r : ℕ => u0 ^ 2 / (u0 + r * Δ)) hStep17 R
    beta_reduce at key
    have h0 : Δ * (u0 / (u0 + ((0 : ℕ) : ℝ) * Δ)) ^ 2 = Δ := by
      rw [Nat.cast_zero, zero_mul, add_zero, div_self hu0.ne', one_pow, mul_one]
    have hF0 : u0 ^ 2 / (u0 + ((0 : ℕ) : ℝ) * Δ) = u0 := by
      rw [Nat.cast_zero, zero_mul, add_zero, sq, mul_div_assoc, div_self hu0.ne', mul_one]
    have hTermNonneg28 : 0 ≤ u0 ^ 2 / (u0 + (R : ℝ) * Δ) := by positivity
    linarith

theorem sum_weighted_inv_step_le {u0 Δ T : ℝ} (hu0 : 0 < u0) (hΔ : 0 < Δ) (hT : 0 ≤ T) {R : ℕ}
    (hRT : ((R : ℝ) - 1) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 * (u0 + r * Δ) ≤
      u0 * Δ + u0 ^ 2 * Real.log (1 + T / u0) := by
  have hLogNonneg54 : 0 ≤ Real.log (1 + T / u0) := Real.log_nonneg (by
    have : 0 ≤ T / u0 := by positivity
    linarith)
  cases R with
  | zero => simp; positivity
  | succ R =>
    have hRTAux : (R : ℝ) * Δ ≤ T := by push_cast at hRT; linarith
    have hStep17 : ∀ r : ℕ, Δ * (u0 / (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) ^ 2 *
        (u0 + ((r + 1 : ℕ) : ℝ) * Δ) ≤
        -(u0 ^ 2 * Real.log (u0 + (r : ℝ) * Δ)) -
          -(u0 ^ 2 * Real.log (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) := by
      intro r
      have hx : 0 < u0 + (r : ℝ) * Δ := by positivity
      have hy : u0 + ((r + 1 : ℕ) : ℝ) * Δ = (u0 + (r : ℝ) * Δ) + Δ := by push_cast; ring
      rw [hy]
      have hxy : 0 < u0 + (r : ℝ) * Δ + Δ := by linarith
      have e : Δ * (u0 / (u0 + (r : ℝ) * Δ + Δ)) ^ 2 * (u0 + (r : ℝ) * Δ + Δ) =
          u0 ^ 2 * (Δ / (u0 + (r : ℝ) * Δ + Δ)) := by
        field_simp
      rw [e]
      have h := mul_le_mul_of_nonneg_left (div_add_le_log_sub_log hx hΔ.le) (sq_nonneg u0)
      linarith
    have key := sum_le_of_le_sub_succ
      (g := fun r : ℕ => Δ * (u0 / (u0 + r * Δ)) ^ 2 * (u0 + r * Δ))
      (F := fun r : ℕ => -(u0 ^ 2 * Real.log (u0 + r * Δ))) hStep17 R
    beta_reduce at key
    have h0 : Δ * (u0 / (u0 + ((0 : ℕ) : ℝ) * Δ)) ^ 2 * (u0 + ((0 : ℕ) : ℝ) * Δ) = u0 * Δ := by
      rw [Nat.cast_zero, zero_mul, add_zero, div_self hu0.ne', one_pow, mul_one, mul_comm]
    have hF0 : -(u0 ^ 2 * Real.log (u0 + ((0 : ℕ) : ℝ) * Δ)) = -(u0 ^ 2 * Real.log u0) := by
      rw [Nat.cast_zero, zero_mul, add_zero]
    have hl := mul_le_mul_of_nonneg_left (log_add_sub_log_le_log_one_add_div hu0 hΔ R hRTAux) (sq_nonneg u0)
    rw [mul_sub] at hl
    refine key.trans ?_
    rw [h0, hF0]
    linarith

theorem sum_mul_reciprocal_decay_le {u0 Δ T : ℝ} (hu0 : 0 < u0) (hΔ : 0 < Δ) (hT : 0 ≤ T) {R : ℕ}
    (hRT : ((R : ℝ) - 1) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ≤ Δ + logScaleBound u0 T := by
  unfold logScaleBound
  have hLogNonneg54 : 0 ≤ Real.log (1 + T / u0) := Real.log_nonneg (by
    have : 0 ≤ T / u0 := by positivity
    linarith)
  cases R with
  | zero => simp; positivity
  | succ R =>
    have hRTAux : (R : ℝ) * Δ ≤ T := by push_cast at hRT; linarith
    have hStep17 : ∀ r : ℕ, Δ * (u0 / (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) ≤
        -(u0 * Real.log (u0 + (r : ℝ) * Δ)) -
          -(u0 * Real.log (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) := by
      intro r
      have hx : 0 < u0 + (r : ℝ) * Δ := by positivity
      have hy : u0 + ((r + 1 : ℕ) : ℝ) * Δ = (u0 + (r : ℝ) * Δ) + Δ := by push_cast; ring
      rw [hy]
      have e : Δ * (u0 / (u0 + (r : ℝ) * Δ + Δ)) = u0 * (Δ / (u0 + (r : ℝ) * Δ + Δ)) := by
        rw [mul_div_assoc', mul_div_assoc', mul_comm]
      rw [e]
      have h := mul_le_mul_of_nonneg_left (div_add_le_log_sub_log hx hΔ.le) hu0.le
      linarith
    have key := sum_le_of_le_sub_succ
      (g := fun r : ℕ => Δ * (u0 / (u0 + r * Δ)))
      (F := fun r : ℕ => -(u0 * Real.log (u0 + r * Δ))) hStep17 R
    beta_reduce at key
    have h0 : Δ * (u0 / (u0 + ((0 : ℕ) : ℝ) * Δ)) = Δ := by
      rw [Nat.cast_zero, zero_mul, add_zero, div_self hu0.ne', mul_one]
    have hF0 : -(u0 * Real.log (u0 + ((0 : ℕ) : ℝ) * Δ)) = -(u0 * Real.log u0) := by
      rw [Nat.cast_zero, zero_mul, add_zero]
    have hl := mul_le_mul_of_nonneg_left (log_add_sub_log_le_log_one_add_div hu0 hΔ R hRTAux) hu0.le
    rw [mul_sub] at hl
    refine key.trans ?_
    rw [h0, hF0]
    linarith

theorem sum_mul_exp_neg_half_le {Δ : ℝ} (hΔ : 0 < Δ) (R : ℕ) :
    ∑ r ∈ Finset.range R, Δ * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Δ + 2 := by
  cases R with
  | zero => simp; linarith
  | succ R =>
    have hStep17 : ∀ r : ℕ, Δ * Real.exp (-(((r + 1 : ℕ) : ℝ) * Δ / 2)) ≤
        2 * Real.exp (-((r : ℝ) * Δ / 2)) - 2 * Real.exp (-(((r + 1 : ℕ) : ℝ) * Δ / 2)) := by
      intro r
      have hE := Real.exp_pos (-(((r + 1 : ℕ) : ℝ) * Δ / 2))
      have e : Real.exp (-((r : ℝ) * Δ / 2)) =
          Real.exp (-(((r + 1 : ℕ) : ℝ) * Δ / 2)) * Real.exp (Δ / 2) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [e]
      have h := Real.add_one_le_exp (Δ / 2)
      nlinarith [mul_nonneg hE.le (by linarith : (0 : ℝ) ≤ Real.exp (Δ / 2) - (Δ / 2 + 1))]
    have key := sum_le_of_le_sub_succ
      (g := fun r : ℕ => Δ * Real.exp (-((r : ℝ) * Δ / 2)))
      (F := fun r : ℕ => 2 * Real.exp (-((r : ℝ) * Δ / 2))) hStep17 R
    beta_reduce at key
    have h0 : Δ * Real.exp (-(((0 : ℕ) : ℝ) * Δ / 2)) = Δ := by simp
    have hF0 : 2 * Real.exp (-(((0 : ℕ) : ℝ) * Δ / 2)) = 2 := by simp
    have hTermNonneg28 : 0 ≤ 2 * Real.exp (-((R : ℝ) * Δ / 2)) := by positivity
    linarith

end ZetaTheory.TargetApprox
