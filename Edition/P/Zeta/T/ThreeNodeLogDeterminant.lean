/- Reading edition
Computes logarithmic sums of scaled binomial coefficients over three nodes using closed
forms for quadratic sums, showing the totals are node-independent and expressing weighted
sums through the torus conjugate constant.
-/

module
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter.ThreeNodeLogDet

private lemma A_pos2 (v : Fin 3) : 0 < A v := by
  fin_cases v <;> simp [A]

private lemma complement_weight_pos2 (v : Fin 3) : 0 < complementWeight v := by
  fin_cases v <;> simp [complementWeight, A] <;> norm_num

private lemma det_eq_four_div_one_hundred_twenty_five2 : det = 4 / 125 := by
  simp only [det, kernelConst, offDiagBlock, hPowLe34]; norm_num

private lemma det_pos3 : 0 < det := by
  rw [det_eq_four_div_one_hundred_twenty_five2]; norm_num

private lemma la_pos (v : Fin 3) : 0 < la v :=
  Real.sqrt_pos.mpr (mul_pos (complement_weight_pos2 v) (A_pos2 v))

private lemma la_sq_eq_complement_weight_mul_A (v : Fin 3) : la v ^ 2 = complementWeight v * A v :=
  Real.sq_sqrt (mul_pos (complement_weight_pos2 v) (A_pos2 v)).le

private lemma A_sum_eq_one : A 0 + A 1 + A 2 = 1 := by
  simp [A]; norm_num

private lemma log_A_sum_eq :
    Real.log (A 0) + Real.log (A 1) + Real.log (A 2) = 2 * Real.log (Real.sqrt det) := by
  have h : A 0 * A 1 * A 2 = det := by rw [det_eq_four_div_one_hundred_twenty_five2]; simp [A]; norm_num
  rw [Real.log_sqrt det_pos3.le, ← h, Real.log_mul (mul_pos (A_pos2 0) (A_pos2 1)).ne' (A_pos2 2).ne',
    Real.log_mul (A_pos2 0).ne' (A_pos2 1).ne']
  ring

private lemma log_sd_eq (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    Real.log (sd r v l) = Real.log ((r.choose l : ℕ) : ℝ) / 2 +
      ((r : ℝ) - 2 * ((l : ℕ) : ℝ)) * Real.log (la v) + ((l : ℕ) : ℝ) * Real.log (Real.sqrt det) := by
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have hc : (0 : ℝ) < ((r.choose l : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have hla := la_pos v
  have hd : 0 < Real.sqrt det := Real.sqrt_pos.mpr det_pos3
  unfold sd
  rw [Real.log_mul (mul_ne_zero (Real.sqrt_pos.mpr hc).ne' (pow_ne_zero _ hla.ne'))
      (pow_ne_zero _ (div_pos hd hla).ne'),
    Real.log_mul (Real.sqrt_pos.mpr hc).ne' (pow_ne_zero _ hla.ne'), Real.log_pow, Real.log_pow,
    Real.log_div hd.ne' hla.ne', Real.log_sqrt hc.le, Nat.cast_sub hl]
  ring

private lemma sum_range_quadratic (n : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range n, (a + b * (i : ℝ) + c * (i : ℝ) ^ 2) =
      a * n + b * (n * (n - 1) / 2) + c * (n * (n - 1) * (2 * n - 1) / 6) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma fin_quadratic_sum (r : ℕ) (a b c : ℝ) :
    ∑ l : Fin (r + 1), (a + b * ((l : ℕ) : ℝ) + c * ((l : ℕ) : ℝ) ^ 2) =
      a * (r + 1) + b * ((r + 1) * r / 2) + c * ((r + 1) * r * (2 * r + 1) / 6) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => a + b * (i : ℝ) + c * (i : ℝ) ^ 2) (r + 1), sum_range_quadratic]
  push_cast; ring

private lemma sum_log_sd_eq (r : ℕ) (v : Fin 3) :
    ∑ l, Real.log (sd r v l) = (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 2 +
      ((r + 1) * r / 2) * Real.log (Real.sqrt det) := by
  have e : ∀ l : Fin (r + 1), Real.log (sd r v l) = (1 / 2) * Real.log ((r.choose l : ℕ) : ℝ) +
      ((r : ℝ) + (-2) * ((l : ℕ) : ℝ) + 0 * ((l : ℕ) : ℝ) ^ 2) * Real.log (la v) +
      (0 + 1 * ((l : ℕ) : ℝ) + 0 * ((l : ℕ) : ℝ) ^ 2) * Real.log (Real.sqrt det) := by
    intro l; rw [log_sd_eq]; ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, fin_quadratic_sum, fin_quadratic_sum]
  ring

private lemma weighted_log_choose_sum (r : ℕ) :
    ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) =
      r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 2 := by
  have h1 : ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) =
      ∑ l : Fin (r + 1), ((l : ℕ) : ℝ) * Real.log ((r.choose l : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r : ℝ) - (i : ℝ)) * Real.log ((r.choose i : ℕ) : ℝ))
        (r + 1),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ) * Real.log ((r.choose i : ℕ) : ℝ)) (r + 1),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [show r + 1 - 1 - j = r - j by omega]
    rw [Nat.choose_symm hj', Nat.cast_sub hj']
    ring
  have h2 : ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) +
      ∑ l : Fin (r + 1), ((l : ℕ) : ℝ) * Real.log ((r.choose l : ℕ) : ℝ) =
      r * ∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  linarith

private lemma weighted_log_sd_sum (r : ℕ) (v : Fin 3) :
    ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 4 +
      ((r + 1) * r * (r + 2) / 6) * Real.log (la v) +
      ((r + 1) * r * (r - 1) / 6) * Real.log (Real.sqrt det) := by
  have e : ∀ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      (1 / 2) * (((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ)) +
      ((r : ℝ) ^ 2 + (-3 * (r : ℝ)) * ((l : ℕ) : ℝ) + 2 * ((l : ℕ) : ℝ) ^ 2) * Real.log (la v) +
      (0 + (r : ℝ) * ((l : ℕ) : ℝ) + (-1) * ((l : ℕ) : ℝ) ^ 2) * Real.log (Real.sqrt det) := by
    intro l; rw [log_sd_eq]; ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, fin_quadratic_sum, fin_quadratic_sum, weighted_log_choose_sum]
  ring

private lemma log_la_sq_div_sqrt_det (v : Fin 3) :
    Real.log (la v ^ 2 / Real.sqrt det) = 2 * Real.log (la v) - Real.log (Real.sqrt det) := by
  rw [Real.log_div (pow_ne_zero _ (la_pos v).ne') (Real.sqrt_pos.mpr det_pos3).ne', Real.log_pow]
  push_cast; ring

theorem sum_log_sd_node_indep (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) := by
  rw [sum_log_sd_eq, sum_log_sd_eq]

theorem weighted_log_ratio_eq : ∑ v, complementWeight v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = indicatorWeight := by
  have e : ∀ v : Fin 3, Real.log (la v ^ 2 / Real.sqrt det) =
      Real.log (complementWeight v) + Real.log (A v) - Real.log (Real.sqrt det) := by
    intro v
    rw [Real.log_div (pow_ne_zero _ (la_pos v).ne') (Real.sqrt_pos.mpr det_pos3).ne', la_sq_eq_complement_weight_mul_A,
      Real.log_mul (complement_weight_pos2 v).ne' (A_pos2 v).ne']
  simp only [e]
  unfold indicatorWeight
  simp only [Fin.sum_univ_three, complementWeight]
  linear_combination (1 / 2 : ℝ) * log_A_sum_eq + (Real.log (Real.sqrt det) / 2) * A_sum_eq_one

theorem weighted_sum_log_sd_eq (r : ℕ) (v' : Fin 3) :
    ∑ v, complementWeight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (tetrahedralNumber r : ℝ) * indicatorWeight := by
  have hN : (tetrahedralNumber r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
    unfold tetrahedralNumber
    induction r with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ', Nat.cast_add, ih]
      have h2 : ((n + 2).choose 2 : ℝ) = (n + 2) * (n + 1) / 2 := by
        rw [Nat.cast_choose_two ℝ]; push_cast; ring
      rw [h2]; push_cast; ring
  have hS : complementWeight 0 + complementWeight 1 + complementWeight 2 = 2 := by
    simp only [complementWeight]; linear_combination (-1 : ℝ) * A_sum_eq_one
  simp only [weighted_log_sd_sum, sum_log_sd_eq, ← weighted_log_ratio_eq, log_la_sq_div_sqrt_det, Fin.sum_univ_three, hN]
  linear_combination
    (r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 4 +
      ((r + 1) * r * (r - 1) / 6) * Real.log (Real.sqrt det) +
      (r * (r + 1) * (r + 2) / 6) * Real.log (Real.sqrt det) / 2) * hS

end ZetaTheory.Filter.ThreeNodeLogDet
