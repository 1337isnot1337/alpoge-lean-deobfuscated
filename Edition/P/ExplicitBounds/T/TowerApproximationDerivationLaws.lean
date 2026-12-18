/- Reading edition
Proves subtraction, product and power rules for the Jacobian derivation and shows that
the congruence relations are preserved under corrected differentiation, addition and
multiplication on the left by a polynomial.
-/

import P.ExplicitBounds.W.WeightedCurveTowerApproximationData

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeff_inner_derivative5 (u : K[X][X]) (n : ℕ) :
    (innerDerivative u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [innerDerivative, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem inner_derivative_sub (u v : K[X][X]) : innerDerivative (u - v) = innerDerivative u - innerDerivative v :=
  Polynomial.ext fun n => by simp only [coeff_inner_derivative5, coeff_sub, derivative_sub]

private theorem inner_derivative_mul (u v : K[X][X]) : innerDerivative (u * v) = innerDerivative u * v + u * innerDerivative v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeff_inner_derivative5, coeff_mul, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]

private theorem jacobian_derivation_sub (G u v : K[X][X]) :
    curveTangentDerivative G (u - v) = curveTangentDerivative G u - curveTangentDerivative G v := by
  simp only [curveTangentDerivative, inner_derivative_sub, derivative_sub]; ring

private theorem jacobian_derivation_mul (G u v : K[X][X]) :
    curveTangentDerivative G (u * v) = curveTangentDerivative G u * v + u * curveTangentDerivative G v := by
  simp only [curveTangentDerivative, inner_derivative_mul, derivative_mul]; ring

private theorem jacobian_derivation_self (G : K[X][X]) : curveTangentDerivative G G = 0 := by
  simp only [curveTangentDerivative]; ring

private theorem jacobian_derivation_pow (G u : K[X][X]) (n : ℕ) :
    curveTangentDerivative G (u ^ n) = n * u ^ (n - 1) * curveTangentDerivative G u := by
  induction n with
  | zero =>
    have h : innerDerivative (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [coeff_inner_derivative5, coeff_one]; split_ifs <;> simp
    simp [curveTangentDerivative, h]
  | succ n ih =>
    rw [pow_succ, jacobian_derivation_mul, ih]
    cases n <;> simp [pow_succ]
    ring

private theorem jacobian_derivation_pow_char (p : ℕ) [CharP K p] (G u : K[X][X]) :
    curveTangentDerivative G (u ^ p) = 0 := by
  rw [jacobian_derivation_pow, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem dvd_jacobian_derivation_of_dvd {G x : K[X][X]} (h : G ∣ x) : G ∣ curveTangentDerivative G x := by
  obtain ⟨y, rfl⟩ := h
  rw [jacobian_derivation_mul, jacobian_derivation_self, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem CongruenceRelations.curveTangentDerivative {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : TowerCurveData p a N G b c Δ) {q qs lhsPoly R R' : K[X][X]}
    (h : CongruenceRelations p G b c Δ q qs lhsPoly R R') :
    CongruenceRelations p G b c Δ
      (curveTangentDerivative G q - derivative G * innerXPowPred p * lhsPoly + innerDerivative G * X ^ (p - 1) * qs)
      (curveTangentDerivative G qs) (curveTangentDerivative G lhsPoly)
      (curveTangentDerivative G R - derivative G * innerXPowPred p * R') (curveTangentDerivative G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : Curves2.curveTangentDerivative G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact jacobian_derivation_pow_char p G _
  have hb := jacobian_derivation_pow_char p G b
  have hInnerDerivPowZero := jacobian_derivation_pow_char p G (innerDerivative G)
  have hc : Curves2.curveTangentDerivative G c =
      derivative G * innerDerivative G ^ p * innerXPowPred p - innerDerivative G * derivative G ^ p * X ^ (p - 1) := by
    simp only [Curves2.curveTangentDerivative, hA.hDerivC, hA.hDerivYC]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.hGDvdDeltaSub (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (Curves2.curveTangentDerivative G q - derivative G * innerXPowPred p * lhsPoly +
          innerDerivative G * X ^ (p - 1) * qs) - b ^ p * c * Curves2.curveTangentDerivative G qs -
          (Curves2.curveTangentDerivative G R - derivative G * innerXPowPred p * R') =
        Curves2.curveTangentDerivative G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * innerXPowPred p * (C (Δ ^ p) * lhsPoly - b ^ p * innerDerivative G ^ p * qs - R') +
          innerDerivative G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [jacobian_derivation_sub, jacobian_derivation_mul, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (dvd_jacobian_derivation_of_dvd h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert dvd_jacobian_derivation_of_dvd h₂ using 1
    simp only [jacobian_derivation_sub, jacobian_derivation_mul, hΔ, hb, hInnerDerivPowZero]; ring

theorem CongruenceRelations.mul_left2 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs lhsPoly R R' : K[X][X]} (w : K[X][X]) (h : CongruenceRelations p G b c Δ q qs lhsPoly R R') :
    CongruenceRelations p G b c Δ (w * q) (w * qs) (w * lhsPoly) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

theorem CongruenceRelations.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs lhsPoly R R' q₂ qsTwo hRTwo R₂ R₂' : K[X][X]} (h : CongruenceRelations p G b c Δ q qs lhsPoly R R')
    (h₂ : CongruenceRelations p G b c Δ q₂ qsTwo hRTwo R₂ R₂') :
    CongruenceRelations p G b c Δ (q + q₂) (qs + qsTwo) (lhsPoly + hRTwo) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

theorem tower_approximation_one {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    CongruenceRelations p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end

end ArithBounds.Curves2
