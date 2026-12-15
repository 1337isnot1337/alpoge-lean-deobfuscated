/- Reading edition
Bounds heights of polynomial values at bounded natural numbers and recovers coefficient
height bounds from values at consecutive integers by interpolation.
-/

import Mathlib.LinearAlgebra.Lagrange
import P.Roth.S.ScalarHeightArithmeticAndEmbeddings
import P.Roth.S.ScalarHeightProductAndSumReduction
import P.Roth.N.NormalizedNumberFieldLogHeights
import P.Roth.H.HeightIntegerPowerScaling

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

private theorem log_two_le_one3 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem height_int_cast_le_abs {K : Type} [Field K] [NumberField K] (z : ℤ) :
    scalarHeight (z : K) ≤ |(z : ℝ)| := by
  have h1 := (scalar_height_basic_facts K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  linarith

private theorem height_nat_cast_le2 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    scalarHeight (m : K) ≤ m := by
  have h := height_int_cast_le_abs (K := K) (m : ℤ)
  simpa using h

private theorem height_neg_nat_cast_le {K : Type} [Field K] [NumberField K] (m : ℕ) :
    scalarHeight (-(m : K)) ≤ m := by
  have h := height_int_cast_le_abs (K := K) (-(m : ℤ))
  simpa using h

private theorem height_mul_le {K : Type} [Field K] [NumberField K] (a b : K) :
    scalarHeight (a * b) ≤ scalarHeight a + scalarHeight b :=
  (scalar_height_bounds_of_identities normalized_log_height_identities K a b).1

private theorem height_add_le2 {K : Type} [Field K] [NumberField K] (a b : K) :
    scalarHeight (a + b) ≤ scalarHeight a + scalarHeight b + Real.log 2 :=
  (scalar_height_bounds_of_identities normalized_log_height_identities K a b).2

private theorem height_pow_eq {K : Type} [Field K] [NumberField K] (a : K) (l : ℕ) :
    scalarHeight (a ^ l) = l * scalarHeight a := by
  have h := height_zpow_of_logHeight_bridge normalized_log_height_identities K a (l : ℤ)
  simpa using h

private theorem height_inv_eq {K : Type} [Field K] [NumberField K] (a : K) :
    scalarHeight a⁻¹ = scalarHeight a := by
  simpa using height_zpow_of_logHeight_bridge normalized_log_height_identities K a (-1)

def evaluationHeightBound (E h n : ℕ) : ℕ := (E + 1) * (h + E * n + 1)

theorem height_eval_nat_cast_le {K : Type} [Field K] [NumberField K] {p : K[X]} {E h n j : ℕ}
    (hDegLe98 : p.natDegree ≤ E) (hh : ∀ l, scalarHeight (p.coeff l) ≤ h) (hj : j ≤ n) :
    scalarHeight (p.eval (j : K)) ≤ evaluationHeightBound E h n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hDegLe98)]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hTermHt : ∀ l ∈ Finset.range (E + 1),
      scalarHeight (p.coeff l * (j : K) ^ l) ≤ (h : ℝ) + E * n := by
    intro l hl
    have hl' : (l : ℝ) ≤ E := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := height_mul_le (p.coeff l) ((j : K) ^ l)
    rw [height_pow_eq] at h1
    have h2 := height_nat_cast_le2 (K := K) j
    have h3 : (l : ℝ) * scalarHeight (j : K) ≤ E * n :=
      mul_le_mul hl' (h2.trans hj') ((scalar_height_basic_facts K).2.2.1 _) (Nat.cast_nonneg E)
    linarith [hh l]
  have hsum := (scalar_height_basic_facts K).1 ℕ (Finset.range (E + 1))
    (fun l => p.coeff l * (j : K) ^ l)
  have hle := Finset.sum_le_sum hTermHt
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have hLogTwoMul : ((E : ℝ) + 1) * Real.log 2 ≤ (E : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_two_le_one3
  unfold evaluationHeightBound
  push_cast at hle hsum ⊢
  linarith

private theorem height_coeff_prod_linear_factors_le {K : Type} [Field K] [NumberField K]
    (n : ℕ) (S : Finset ℕ) :
    (∀ l ∈ S, l ≤ n) → ∀ t, scalarHeight ((∏ l ∈ S, (X - C (l : K))).coeff t) ≤
      3 ^ S.card * ((n : ℝ) + 1) := by
  have h0 : scalarHeight (0 : K) ≤ 0 := by
    simpa using (scalar_height_basic_facts K).1 Unit ∅ fun _ => (0 : K)
  induction S using Finset.induction_on with
  | empty =>
    intro _ t
    have h1 : scalarHeight (1 : K) ≤ 0 := by
      simpa using (scalar_height_basic_facts K).2.1 Unit ∅ fun _ => (0 : K)
    have hn : (0 : ℝ) ≤ 3 ^ (∅ : Finset ℕ).card * ((n : ℝ) + 1) := by positivity
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · linarith
    · linarith
  | insert a S ha ih =>
    intro hS t
    have hS' : ∀ l ∈ S, l ≤ n := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    have han : (a : ℝ) ≤ n := by exact_mod_cast hS a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hF : 0 ≤ (3 : ℝ) ^ S.card * ((n : ℝ) + 1) := by positivity
    have hNLeMul : (n : ℝ) + 1 ≤ 3 ^ S.card * ((n : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have hCoeffBound : scalarHeight ((X * ∏ l ∈ S, (X - C (l : K))).coeff t) ≤
        3 ^ S.card * ((n : ℝ) + 1) := by
      cases t with
      | zero => rw [coeff_X_mul_zero]; exact h0.trans hF
      | succ t => rw [coeff_X_mul]; exact ih hS' t
    have hCoeffEq : ((X - C (a : K)) * ∏ l ∈ S, (X - C (l : K))).coeff t =
        (X * ∏ l ∈ S, (X - C (l : K))).coeff t +
          (-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      ring
    rw [hCoeffEq]
    have h1 := height_add_le2 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t)
      ((-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t)
    have h2 := height_mul_le (-(a : K)) ((∏ l ∈ S, (X - C (l : K))).coeff t)
    have h3 := height_neg_nat_cast_le (K := K) a
    have h4 := ih hS' t
    have hLogTwoMul := log_two_le_one3
    linarith

def interpolationHeightBound (n H : ℕ) : ℕ :=
  (n + 1) * (H + (n + 1) * n + 3 ^ (n + 1) * (n + 1) + 1)

theorem coeff_height_le_of_eval_height_le {K : Type} [Field K] [NumberField K] {q : K[X]} {n H : ℕ}
    (hDegLe98 : q.natDegree ≤ n) (hEvalHt : ∀ j ≤ n, scalarHeight (q.eval (j : K)) ≤ H) (t : ℕ) :
    scalarHeight (q.coeff t) ≤ interpolationHeightBound n H := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => (j : K)) (Finset.range (n + 1) : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have hqDegLt : q.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hq := Lagrange.eq_interpolate hinj hqDegLt
  have hbasis : ∀ j, Lagrange.basis (Finset.range (n + 1)) (fun j : ℕ => (j : K)) j =
      C (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        ∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K)) := by
    intro j
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hcoeff : q.coeff t = ∑ j ∈ Finset.range (n + 1), q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) := by
    conv_lhs => rw [hq]
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbasis j, coeff_C_mul, coeff_C_mul]
  rw [hcoeff]
  have hTermHt : ∀ j ∈ Finset.range (n + 1), scalarHeight (q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)) ≤
      (H : ℝ) + (n + 1) * n + 3 ^ (n + 1) * (n + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hmem : ∀ l ∈ (Finset.range (n + 1)).erase j, l ≤ n := fun l hl =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
    have hcard : ((Finset.range (n + 1)).erase j).card ≤ n + 1 :=
      Finset.card_erase_le.trans (Finset.card_range _).le
    have hCardLe : (((Finset.range (n + 1)).erase j).card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
    have hc : scalarHeight (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) ≤
        (n + 1) * n := by
      have hp := (scalar_height_basic_facts K).2.1 ℕ ((Finset.range (n + 1)).erase j)
        (fun l => ((j : K) - l)⁻¹)
      have hl : ∀ l ∈ (Finset.range (n + 1)).erase j, scalarHeight (((j : K) - l)⁻¹) ≤ n := by
        intro l hl
        rw [height_inv_eq]
        have h1 := height_int_cast_le_abs (K := K) ((j : ℤ) - l)
        push_cast at h1
        have hl' : (l : ℝ) ≤ n := by exact_mod_cast hmem l hl
        have hab : |(j : ℝ) - l| ≤ n :=
          abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)],
            by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
        linarith
      have hSumBound := Finset.sum_le_sum hl
      beta_reduce at hp hSumBound
      rw [Finset.sum_const, nsmul_eq_mul] at hSumBound
      have h3 : (((Finset.range (n + 1)).erase j).card : ℝ) * n ≤ (n + 1) * n :=
        mul_le_mul_of_nonneg_right hCardLe (Nat.cast_nonneg n)
      linarith
    have hP := height_coeff_prod_linear_factors_le (K := K) n ((Finset.range (n + 1)).erase j)
      hmem t
    have hPowCardLe : (3 : ℝ) ^ ((Finset.range (n + 1)).erase j).card ≤ 3 ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hP' : scalarHeight ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) ≤
        3 ^ (n + 1) * ((n : ℝ) + 1) :=
      hP.trans (mul_le_mul_of_nonneg_right hPowCardLe (by positivity))
    have h1 := height_mul_le (q.eval (j : K))
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h2 := height_mul_le (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹)
      ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h3 := hEvalHt j hjn
    linarith
  have hsum := (scalar_height_basic_facts K).1 ℕ (Finset.range (n + 1)) (fun j => q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t))
  have hle := Finset.sum_le_sum hTermHt
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have hLogTwoMul : ((n : ℝ) + 1) * Real.log 2 ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_two_le_one3
  unfold interpolationHeightBound
  push_cast at hle hsum ⊢
  linarith

end ArithmeticCore.Roth2.Positivity2
