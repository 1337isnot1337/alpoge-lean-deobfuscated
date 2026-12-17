/- Reading edition
Bounds the heights of coefficients of Laurent reduction matrix entries over
number fields by estimating each recursive reduction step. Warning:
hCoeffHeight10 and hMainIneq6 each bind two different facts in this module.
-/

import P.Roth.L.LaurentMonomialReductionMatrix
import P.Roth.S.ScalarHeightArithmeticAndEmbeddings
import P.Roth.S.ScalarHeightProductAndSumReduction
import P.Roth.N.NormalizedNumberFieldLogHeights

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

private theorem scalar_height_zero_le_zero {K : Type} [Field K] [NumberField K] : scalarHeight (0 : K) ≤ 0 := by
  have := (scalar_height_basic_facts K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem scalar_height_one_le_zero {K : Type} [Field K] [NumberField K] : scalarHeight (1 : K) ≤ 0 := by
  have := (scalar_height_basic_facts K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem scalar_height_int_cast_mul_le {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : scalarHeight ((z : K) * y) ≤ D₀ + scalarHeight y := by
  have h0 := ((scalar_height_bounds_of_identities normalized_log_height_identities) K (z : K) y).1
  have h1 := (scalar_height_basic_facts K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem log_two_le_one2 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem scalar_height_coeff_add_sum_scaled_le {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, scalarHeight (P.coeff l) ≤ F) (hQ : ∀ i l, scalarHeight ((Q i).coeff l) ≤ F)
    (ha : ∀ i, scalarHeight (a i) ≤ A) (l : ℕ) :
    scalarHeight ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (scalar_height_bounds_of_identities normalized_log_height_identities) K y z
  have hXQCoeffLe : ∀ i, scalarHeight ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact scalar_height_zero_le_zero.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have hCoeffHeight10 : ∀ i, scalarHeight (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (hXQCoeffLe i))
  have hsum := (scalar_height_basic_facts K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, scalarHeight (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hCoeffHeight10 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hLogTwoLeOne := log_two_le_one2
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one2
  have h4 := hP l
  nlinarith

private theorem scalar_height_monomial_reduction_coeff_le {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, scalarHeight (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      scalarHeight ((monomialReduction D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [monomialReduction] using scalar_height_zero_le_zero
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have hProductBound : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [monomialReduction]
    split_ifs with hMainIneq6 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact scalar_height_one_le_zero.trans hB
        · exact scalar_height_zero_le_zero.trans hB
      · rw [coeff_zero]
        exact scalar_height_zero_le_zero.trans hB
    · refine (scalar_height_coeff_add_sum_scaled_le _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans hProductBound
      have := scalar_height_int_cast_mul_le (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (scalar_height_coeff_add_sum_scaled_le _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans hProductBound
      have := scalar_height_int_cast_mul_le (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact scalar_height_zero_le_zero.trans hB

theorem reduction_matrix_coeff_height_le {K : Type} [Field K] [NumberField K] {s m : ℕ} (D₀ h : ℕ)
    (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, scalarHeight (c i) ≤ h) (a b : Fin s → Fin (2 * exponentRange s D₀)) (l : ℕ) :
    scalarHeight ((laurentReductionMatrix D₀ c e a b).coeff l) ≤ coeffHeightBound s m D₀ h := by
  have hR := scalar_height_monomial_reduction_coeff_le (exponentRange s D₀) D₀ h c e he hc (monomialCountBound s D₀)
  simp only [laurentReductionMatrix, finsetSum_coeff, coeff_C_mul]
  have hCoeffHeight10 : ∀ i, scalarHeight (c i * (monomialReduction (exponentRange s D₀) c e (monomialCountBound s D₀)
      (centeredIntegerVector (exponentRange s D₀) a + e i) b).coeff l) ≤
      h + monomialCountBound s D₀ * ((m : ℝ) + 1) ^ monomialCountBound s D₀ * (h + D₀ + 1) :=
    fun i => ((scalar_height_bounds_of_identities normalized_log_height_identities) K _ _).1.trans
      (add_le_add (hc i) (hR _ _ _))
  have hsum := (scalar_height_basic_facts K).1 (Fin m) Finset.univ (fun i => c i *
    (monomialReduction (exponentRange s D₀) c e (monomialCountBound s D₀)
      (centeredIntegerVector (exponentRange s D₀) a + e i) b).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hCoeffHeight10 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (m : ℝ) * Real.log 2 ≤ m :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one2
  have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ monomialCountBound s D₀ := by positivity
  have hMainIneq6 : (h : ℝ) + monomialCountBound s D₀ * ((m : ℝ) + 1) ^ monomialCountBound s D₀ * (h + D₀ + 1)
      + 1 ≤ ((m : ℝ) + 1) ^ monomialCountBound s D₀ * (monomialCountBound s D₀ * (h + D₀ + 1) + 1)
        + h + 1 := by nlinarith
  have hout := mul_le_mul_of_nonneg_left hMainIneq6 (Nat.cast_nonneg (α := ℝ) m)
  unfold coeffHeightBound
  push_cast
  nlinarith

end ArithmeticCore.Roth2.Positivity2
