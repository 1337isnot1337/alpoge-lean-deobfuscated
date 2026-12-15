/- Reading edition
Defines a cleared Schwarzian differential equation and proves that matching initial
coefficients and residual divisibility by Xᴺ imply agreement modulo Xᴺ⁻¹ at j0 equal to
zero or 1728.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates

@[expose] public section

namespace ArithmeticResults

open PowerSeries

variable {K : Type} [Field K]

noncomputable def schwarzianResidual (j₀ : K) (φ : K⟦X⟧) : K⟦X⟧ :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2 * ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)) +
    derivative φ ^ 4 * ((C j₀ + φ) ^ 2 - 1968 * (C j₀ + φ) + 2654208) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2) -
    derivative φ ^ 2 * ((C j₀ + X) ^ 2 - 1968 * (C j₀ + X) + 2654208) *
      ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)

theorem schwarzian_residual_of_adapted_lift {j₀ u : K} {φ : K⟦X⟧} (h : IsNormalizedSchwarzianSolution j₀ u φ) : schwarzianResidual j₀ φ = 0 := by
  have := h.2.2 _ _ rfl rfl
  unfold schwarzianResidual
  rw [this]; ring

private def schwarzianNumerator {R : Type*} [CommRing R] (c X y y₁ y₂ y₃ : R) : R :=
  (2 * y₁ * y₃ - 3 * y₂ ^ 2) *
      ((c + X) ^ 2 * (c + X - 1728) ^ 2 * ((c + y) ^ 2 * (c + y - 1728) ^ 2)) +
    y₁ ^ 4 * ((c + y) ^ 2 - 1968 * (c + y) + 2654208) * ((c + X) ^ 2 * (c + X - 1728) ^ 2) -
    y₁ ^ 2 * ((c + X) ^ 2 - 1968 * (c + X) + 2654208) * ((c + y) ^ 2 * (c + y - 1728) ^ 2)

private theorem schwarzian_residual_eq_polynomial (j₀ : K) (φ : K⟦X⟧) :
    schwarzianResidual j₀ φ = schwarzianNumerator (C j₀) X φ (derivative φ) (derivative (derivative φ))
      (derivative (derivative (derivative φ))) := rfl

private theorem residual_difference_at_zero {R : Type*} [CommRing R] (c X Y s0 p1 p2 hStep16 D hKPow E2 W GeometricPointStabilizers m : R)
    (hc : c = 0) (hW : X * W = Y * (m * (m + 1) * (m + 2) * D + X * GeometricPointStabilizers)) :
    schwarzianNumerator c X (X * (s0 + X * Y * D)) (p1 + X * Y * ((m + 2) * D + X * hKPow)) (p2 + Y * E2) (hStep16 +
      W) - schwarzianNumerator c X (X * s0) p1 p2 hStep16 =
      X ^ 3 * Y * (2 * (X - 1728) ^ 2 * (X ^ 2 * ((m + 2) * D + X * hKPow) * (hStep16 + W) * ((s0 + X * Y
        * D)
      ^ 2 * ((X * (s0 + X * Y * D)) - 1728) ^ 2) + p1 * (m * (m + 1) * (m + 2) * D + X * GeometricPointStabilizers) *
        ((s0 + X
      * Y * D) ^ 2 * ((X * (s0 + X * Y * D)) - 1728) ^ 2) + X ^ 2 * p1 * hStep16 * D * (((s0 + X * Y *
        D) +
      s0) * ((X * (s0 + X * Y * D)) - 1728) ^ 2 + X * s0 ^ 2 * ((X * (s0 + X * Y * D)) + (X * s0) -
      3456))) - 3 * X * (X - 1728) ^ 2 * (E2 * ((p2 + Y * E2) + p2) * ((s0 + X * Y * D) ^ 2 * ((X
        * (s0
      + X * Y * D)) - 1728) ^ 2) + X * p2 ^ 2 * D * (((s0 + X * Y * D) + s0) * ((X * (s0 + X * Y *
        D))
      - 1728) ^ 2 + X * s0 ^ 2 * ((X * (s0 + X * Y * D)) + (X * s0) - 3456))) + (X - 1728) ^ 2 *
        (((m +
      2) * D + X * hKPow) * ((p1 + X * Y * ((m + 2) * D + X * hKPow)) + p1) * ((p1 + X * Y * ((m + 2) *
        D + X
      * hKPow)) ^ 2 + p1 ^ 2) * ((X * (s0 + X * Y * D)) ^ 2 - 1968 * (X * (s0 + X * Y * D)) +
        2654208) +
      p1 ^ 4 * X * D * ((X * (s0 + X * Y * D)) + (X * s0) - 1968)) - (X ^ 2 - 1968 * X + 2654208) *
      (((m + 2) * D + X * hKPow) * ((p1 + X * Y * ((m + 2) * D + X * hKPow)) + p1) * ((s0 + X * Y * D) ^
        2 *
      ((X * (s0 + X * Y * D)) - 1728) ^ 2) + p1 ^ 2 * D * (((s0 + X * Y * D) + s0) * ((X * (s0 + X
        * Y
      * D)) - 1728) ^ 2 + X * s0 ^ 2 * ((X * (s0 + X * Y * D)) + (X * s0) - 3456)))) := by
  subst hc
  unfold schwarzianNumerator
  linear_combination (2 * X ^ 3 * p1 * (X - 1728) ^ 2 * ((s0 + X * Y * D) ^ 2 * ((X * (s0 + X * Y
    * D)) - 1728) ^ 2)) * hW

private theorem residual_difference_at_1728 {R : Type*} [CommRing R] (c X Y s0 p1 p2 hStep16 D hKPow E2 W GeometricPointStabilizers m
  : R)
    (hc : c = 1728) (hW : X * W = Y * (m * (m + 1) * (m + 2) * D + X * GeometricPointStabilizers)) :
    schwarzianNumerator c X (X * (s0 + X * Y * D)) (p1 + X * Y * ((m + 2) * D + X * hKPow)) (p2 + Y * E2) (hStep16 +
      W) - schwarzianNumerator c X (X * s0) p1 p2 hStep16 =
      X ^ 3 * Y * (2 * (1728 + X) ^ 2 * (X ^ 2 * ((m + 2) * D + X * hKPow) * (hStep16 + W) * ((s0 + X * Y
        * D)
      ^ 2 * (1728 + (X * (s0 + X * Y * D))) ^ 2) + p1 * (m * (m + 1) * (m + 2) * D + X * GeometricPointStabilizers) *
        ((s0 + X
      * Y * D) ^ 2 * (1728 + (X * (s0 + X * Y * D))) ^ 2) + X ^ 2 * p1 * hStep16 * D * (((s0 + X * Y *
        D) +
      s0) * (1728 + (X * (s0 + X * Y * D))) ^ 2 + X * s0 ^ 2 * ((X * (s0 + X * Y * D)) + (X * s0) +
      3456))) - 3 * X * (1728 + X) ^ 2 * (E2 * ((p2 + Y * E2) + p2) * ((s0 + X * Y * D) ^ 2 *
        (1728 +
      (X * (s0 + X * Y * D))) ^ 2) + X * p2 ^ 2 * D * (((s0 + X * Y * D) + s0) * (1728 + (X * (s0
        + X *
      Y * D))) ^ 2 + X * s0 ^ 2 * ((X * (s0 + X * Y * D)) + (X * s0) + 3456))) + (1728 + X) ^ 2 *
        (((m
      + 2) * D + X * hKPow) * ((p1 + X * Y * ((m + 2) * D + X * hKPow)) + p1) * ((p1 + X * Y * ((m + 2)
        * D +
      X * hKPow)) ^ 2 + p1 ^ 2) * ((1728 + (X * (s0 + X * Y * D))) ^ 2 - 1968 * (1728 + (X * (s0 + X
        * Y *
      D))) + 2654208) + p1 ^ 4 * X * D * ((X * (s0 + X * Y * D)) + (X * s0) + 1488)) - ((1728 + X)
        ^ 2
      - 1968 * (1728 + X) + 2654208) * (((m + 2) * D + X * hKPow) * ((p1 + X * Y * ((m + 2) * D + X *
        hKPow))
      + p1) * ((s0 + X * Y * D) ^ 2 * (1728 + (X * (s0 + X * Y * D))) ^ 2) + p1 ^ 2 * D * (((s0 +
        X * Y
      * D) + s0) * (1728 + (X * (s0 + X * Y * D))) ^ 2 + X * s0 ^ 2 * ((X * (s0 + X * Y * D)) + (X *
      s0) + 3456)))) := by
  subst hc
  unfold schwarzianNumerator
  linear_combination (2 * X ^ 3 * p1 * (1728 + X) ^ 2 * ((s0 + X * Y * D) ^ 2 * (1728 + (X * (s0 +
    X * Y * D))) ^ 2)) * hW

private theorem X_mul_derivative_X_pow (j : ℕ) :
    (X : K⟦X⟧) * derivative (X ^ j) = (j : K⟦X⟧) * X ^ j := by
  rcases j with _ | j
  · simp
  · rw [Derivation.leibniz_pow, derivative_X, smul_eq_mul, mul_one, nsmul_eq_mul,
      Nat.add_sub_cancel]
    ring

private theorem derivative_mul2 (a b : K⟦X⟧) :
    derivative (a * b) = a * derivative b + b * derivative a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem residual_precision_step [CharZero K] {j₀ : ℤ} (hjZero : j₀ = 0 ∨ j₀ = 1728) {u : K}
    (hu : u ≠ 0) {φ ψ : K⟦X⟧} (hPhiNonneg : constantCoeff φ = 0) (hφ1 : coeff 1 φ = u)
    (hφ : schwarzianResidual (j₀ : K) φ = 0) {m : ℕ} (hn : (X : K⟦X⟧) ^ (m + 2) ∣ ψ - φ)
    (hψ : (X : K⟦X⟧) ^ (m + 4) ∣ schwarzianResidual (j₀ : K) ψ) : (X : K⟦X⟧) ^ (m + 3) ∣ ψ - φ := by
  obtain ⟨D, hD⟩ := hn
  obtain ⟨s0, hs0⟩ : (X : K⟦X⟧) ∣ φ := X_dvd_iff.mpr hPhiNonneg
  have hsZeroConst : constantCoeff s0 = u := by
    have h1 := congrArg (coeff 1) hs0
    rw [hφ1, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h1
    exact h1.symm
  have hDerivConst3 : constantCoeff (derivative φ) = u := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, hφ1]
    simp
  have hY : (X : K⟦X⟧) * derivative (X ^ m) = (m : K⟦X⟧) * X ^ m := X_mul_derivative_X_pow m
  have hPsiAlg : ψ = X * (s0 + X * X ^ m * D) := by
    rw [← sub_add_cancel ψ φ, hD, hs0]
    ring
  have hBasicBound : derivative (X * (s0 + X * X ^ m * D)) = derivative φ + X * X ^ m * (((m : K⟦X⟧) + 2)
    * D + X * derivative D) := by
    have e : X * (s0 + X * X ^ m * D) = φ + X * X * X ^ m * D := by rw [hs0]; ring
    rw [e, map_add, derivative_mul2, derivative_mul2, derivative_mul2, derivative_X]
    linear_combination (X * D) * hY
  have hDistLe5 : derivative (X * X ^ m * (((m : K⟦X⟧) + 2) * D + X * derivative D)) = X ^ m * (((m :
    K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) + X * derivative (((m : K⟦X⟧) + 2)
      * D + X * derivative D)) := by
    rw [derivative_mul2 (X * X ^ m), derivative_mul2, derivative_X]
    linear_combination (((m : K⟦X⟧) + 2) * D + X * derivative D) * hY
  have hCubeLe2 : X * derivative (X ^ m * (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D)
    + X * derivative (((m : K⟦X⟧) + 2) * D + X * derivative D))) = X ^ m * ((m : K⟦X⟧) * ((m :
    K⟦X⟧) + 1) *
      ((m : K⟦X⟧) + 2) * D + X * ((m : K⟦X⟧) * ((m : K⟦X⟧) + 1) * derivative D + (m : K⟦X⟧) *
        derivative (((m : K⟦X⟧) + 2) * D + X
      * derivative D) + derivative (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) +
        X *
      derivative (((m : K⟦X⟧) + 2) * D + X * derivative D)))) := by
    rw [derivative_mul2 (X ^ m)]
    linear_combination (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) + X *
      derivative (((m : K⟦X⟧) + 2) * D + X * derivative D)) * hY
  have hPsiEq : schwarzianResidual (j₀ : K) ψ = schwarzianNumerator (C (j₀ : K)) X (X * (s0 + X * X ^ m * D))
      (derivative φ + X * X ^ m * (((m : K⟦X⟧) + 2) * D + X * derivative D))
      (derivative (derivative φ) + X ^ m * (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X *
        derivative D) + X * derivative (((m : K⟦X⟧) + 2)
      * D + X * derivative D)))
      (derivative (derivative (derivative φ)) + derivative (X ^ m * (((m : K⟦X⟧) + 1) * (((m :
        K⟦X⟧) + 2) * D + X * derivative D) + X * derivative (((m : K⟦X⟧) + 2)
      * D + X * derivative D)))) := by
    rw [schwarzian_residual_eq_polynomial, hPsiAlg, hBasicBound, Derivation.map_add _ (derivative φ), hDistLe5,
      Derivation.map_add _ (derivative (derivative φ))]
  have hPhiEq4 : schwarzianResidual (j₀ : K) φ = schwarzianNumerator (C (j₀ : K)) X (X * s0) (derivative φ)
      (derivative (derivative φ)) (derivative (derivative (derivative φ))) := by
    rw [schwarzian_residual_eq_polynomial, ← hs0]
  have hNonzero : (X : K⟦X⟧) ^ 3 * X ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _
    X_ne_zero)
  obtain ⟨M, c, hM, hPowerBound, hc⟩ : ∃ (M : K⟦X⟧) (c : K), schwarzianResidual (j₀ : K) ψ = X ^ 3 * X ^ m * M ∧
      constantCoeff M = c * constantCoeff D ∧ c ≠ 0 := by
    rcases hjZero with rfl | rfl
    · have key := residual_difference_at_zero (C ((0 : ℤ) : K)) X (X ^ m) s0 (derivative φ)
        (derivative (derivative φ)) (derivative (derivative (derivative φ))) D (derivative D)
        (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) + X * derivative (((m :
          K⟦X⟧) + 2)
        * D + X * derivative D))
        (derivative (X ^ m * (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) + X *
        derivative (((m : K⟦X⟧) + 2) * D + X * derivative D)))) ((m : K⟦X⟧) * ((m : K⟦X⟧) + 1) *
        derivative D + (m : K⟦X⟧) * derivative (((m : K⟦X⟧) + 2) * D + X * derivative D) +
          derivative
        (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) + X * derivative (((m :
          K⟦X⟧) + 2)
        * D + X * derivative D))) (m : K⟦X⟧) (by simp) hCubeLe2
      rw [hPhiEq4] at hφ
      rw [hφ, sub_zero, ← hPsiEq] at key
      refine ⟨_, 2 * 1728 ^ 2 * u ^ 3 * ((m : K) + 1) * (2985984 * ((m : K) + 2) * m + 2654208),
        key, ?_, ?_⟩
      · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, map_one,
        constantCoeff_X,
          hsZeroConst, hDerivConst3, zero_mul, mul_zero, add_zero, sub_zero, zero_sub]
        ring
      · have hpos : ((m : K) + 1) * (2985984 * ((m : K) + 2) * m + 2654208) ≠ 0 := by
          have : (((m + 1) * (2985984 * (m + 2) * m + 2654208) : ℕ) : K) ≠ 0 := by
            rw [Nat.cast_ne_zero]; positivity
          simpa using this
        have h3 : (2 * 1728 ^ 2 * u ^ 3 : K) ≠ 0 := by simp [hu]
        simpa [mul_assoc] using mul_ne_zero h3 hpos
    · have key := residual_difference_at_1728 (C ((1728 : ℤ) : K)) X (X ^ m) s0 (derivative φ)
        (derivative (derivative φ)) (derivative (derivative (derivative φ))) D (derivative D)
        (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) + X * derivative (((m :
          K⟦X⟧) + 2)
        * D + X * derivative D))
        (derivative (X ^ m * (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) + X *
        derivative (((m : K⟦X⟧) + 2) * D + X * derivative D)))) ((m : K⟦X⟧) * ((m : K⟦X⟧) + 1) *
        derivative D + (m : K⟦X⟧) * derivative (((m : K⟦X⟧) + 2) * D + X * derivative D) +
          derivative
        (((m : K⟦X⟧) + 1) * (((m : K⟦X⟧) + 2) * D + X * derivative D) + X * derivative (((m :
          K⟦X⟧) + 2)
        * D + X * derivative D))) (m : K⟦X⟧)
        (by rw [Int.cast_ofNat]; exact map_ofNat C 1728) hCubeLe2
      rw [hPhiEq4] at hφ
      rw [hφ, sub_zero, ← hPsiEq] at key
      refine ⟨_, 2 * 1728 ^ 2 * u ^ 3 * ((m : K) + 1) * (2985984 * ((m : K) + 2) * m + 2239488),
        key, ?_, ?_⟩
      · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, map_one,
        constantCoeff_X,
          hsZeroConst, hDerivConst3, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
        ring
      · have hpos : ((m : K) + 1) * (2985984 * ((m : K) + 2) * m + 2239488) ≠ 0 := by
          have : (((m + 1) * (2985984 * (m + 2) * m + 2239488) : ℕ) : K) ≠ 0 := by
            rw [Nat.cast_ne_zero]; positivity
          simpa using this
        have h3 : (2 * 1728 ^ 2 * u ^ 3 : K) ≠ 0 := by simp [hu]
        simpa [mul_assoc] using mul_ne_zero h3 hpos
  rw [hM, show (m + 4) = 3 + m + 1 by ring, pow_succ, pow_add] at hψ
  have hMulEq5 : (X : K⟦X⟧) ∣ M := (mul_dvd_mul_iff_left hNonzero).mp hψ
  have hD0 : constantCoeff D = 0 := by
    have h0 := X_dvd_iff.mp hMulEq5
    rw [hPowerBound] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  obtain ⟨D', hD'⟩ := X_dvd_iff.mpr hD0
  exact ⟨D', by rw [hD, hD']; ring⟩

theorem sub_dvd_of_residual_precision [CharZero K] {j₀ : ℤ} (hjZero : j₀ = 0 ∨ j₀ = 1728) {u : K} (hu : u
  ≠ 0)
    {φ ψ : K⟦X⟧} (hPhiNonneg : constantCoeff φ = 0) (hφ1 : coeff 1 φ = u) (hPsiNonneg : constantCoeff ψ = 0)
    (hRegular2 : coeff 1 ψ = u) (hφ : schwarzianResidual (j₀ : K) φ = 0) {N : ℕ}
    (hψ : (X : K⟦X⟧) ^ N ∣ schwarzianResidual (j₀ : K) ψ) : (X : K⟦X⟧) ^ (N - 1) ∣ ψ - φ := by
  have h2 : (X : K⟦X⟧) ^ 2 ∣ ψ - φ := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    interval_cases i
    · simp [coeff_zero_eq_constantCoeff_apply, hPhiNonneg, hPsiNonneg]
    · simp [hφ1, hRegular2]
  have key : ∀ m : ℕ, m + 3 ≤ N → (X : K⟦X⟧) ^ (m + 2) ∣ ψ - φ := by
    intro m
    induction m with
    | zero => exact fun _ => h2
    | succ m ih =>
      intro hm
      exact residual_precision_step hjZero hu hPhiNonneg hφ1 hφ (ih (by omega))
        ((pow_dvd_pow _ (by omega)).trans hψ)
  rcases Nat.lt_or_ge N 3 with h | h
  · exact (pow_dvd_pow _ (by omega)).trans h2
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    simpa using key m le_rfl

end ArithmeticResults
