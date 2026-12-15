/- Reading edition
Factors geometric series over multiindices and bounds their coordinate means to obtain the
lower bound pᵐ times the difference between T times the harmonic sum and two.
-/

import P.AuxiliaryPolynomials.M.MultiindexGeometricSeriesFactorization
import Q.AdditionalResults.G.GeometricSeriesMassBounds

open scoped ENNReal
open Finset

namespace ArithmeticCore.AuxiliaryPolynomials

theorem inv_one_sub_eq_ofReal_inv {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  simpa using WittAuxiliary.GeometricPoint2.inv_one_sub_pow_eq_ofReal hr one_pos

theorem ofReal_div_one_sub_eq_mul_inv {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [inv_one_sub_eq_ofReal_inv hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

theorem tsum_nat_mul_geometric {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have hrNeTop : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := WittAuxiliary.GeometricPoint2.toReal_lt_one_of_lt_one hr
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hPointwise : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal hrNeTop]
  simp_rw [hPointwise]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, inv_one_sub_eq_ofReal_inv hr,
    ← ENNReal.ofReal_toReal hrNeTop, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem tsum_coord_mul_prod_geometric {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [tsum_prod_eq_prod_tsum n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases hWitness : v = j
    · subst hWitness
      simp [tsum_nat_mul_geometric (hr v)]
    · simp [hWitness, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

theorem inv_sub_one_le_exp_ratio {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith

theorem sum_succ_powers_le_two_mul_pow {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ p ^ m)]

private noncomputable def coordinateRatio (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ≥0∞ :=
  ratio_const_of_sq_eq p m T ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1))

private noncomputable def coordinateMean (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ :=
  (p : ℝ) ^ ((j : ℕ) + 1) * ((coordinateRatio p m T j).toReal / (1 - (coordinateRatio p m T j).toReal))

private theorem coordinate_ratio_lt_one {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    coordinateRatio p m T j < 1 :=
  pow_lt_one₀ zero_le (geometric_ratio_lt_one hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'

private theorem total_weight_eq_prod_inv (p m : ℕ) (T : ℝ) :
    total_layout_size_le p m T = ∏ j, (1 - coordinateRatio p m T j)⁻¹ :=
  tsum_weighted_pow_eq_prod_inv _ fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)

private theorem weighted_moment_eq_sum_prod {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (model_integral_le_pow p α : ℝ≥0∞) * ratio_const_of_sq_eq p m T ^ residueRatio p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        (coordinateRatio p m T j * (1 - coordinateRatio p m T j)⁻¹) *
        ∏ v, (1 - coordinateRatio p m T v)⁻¹ := by
  have hPowProd : ∀ α : Fin m → ℕ, ratio_const_of_sq_eq p m T ^ residueRatio p α = ∏ j, coordinateRatio p m T j ^ α j := by
    intro α
    simp only [residueRatio, coordinateRatio, ← pow_mul, prod_pow_eq_pow_sum]
  have hGramUpper : ∀ α : Fin m → ℕ, (model_integral_le_pow p α : ℝ≥0∞) * ratio_const_of_sq_eq p m T ^ residueRatio p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, coordinateRatio p m T v ^ α v) := by
    intro α
    rw [hPowProd, model_integral_le_pow, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [hGramUpper]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, tsum_coord_mul_prod_geometric _ (coordinate_ratio_lt_one hp hT) j]
  ring

private theorem coordinate_mean_nonneg {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    0 ≤ coordinateMean p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (WittAuxiliary.GeometricPoint2.toReal_lt_one_of_lt_one (coordinate_ratio_lt_one hp hT j)).le))

private theorem coordinate_ratio_toReal (p m : ℕ) (T : ℝ) (j : Fin m) :
    (coordinateRatio p m T j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
  simp only [coordinateRatio, ratio_const_of_sq_eq, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem coordinate_mean_lower_bound {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤ coordinateMean p m T j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
  have h := mul_le_mul_of_nonneg_left (inv_sub_one_le_exp_ratio hx0)
    (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
  rw [coordinateMean, coordinate_ratio_toReal]
  refine le_of_eq_of_le ?_ h
  field_simp

private theorem sum_coordinate_mean_lower_bound {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    p ^ m * (T * (harmonic m : ℝ) - 2) ≤ ∑ j, coordinateMean p m T j := by
  have hSumBound4 := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => coordinate_mean_lower_bound hp hT j
  have hrange : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have hHarmonic : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have hGeom := sum_succ_powers_le_two_mul_pow (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, hHarmonic] at hSumBound4
  linarith

theorem weightedMeanLowerBound : meanWeightEstimate := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, coordinateMean p m T j, sum_nonneg fun j _ => coordinate_mean_nonneg hp hT j,
    sum_coordinate_mean_lower_bound hp hT, ?_⟩
  · rw [total_weight_eq_prod_inv]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [total_weight_eq_prod_inv]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (coordinate_ratio_lt_one hp hT j)).ne'
  · rw [weighted_moment_eq_sum_prod hp hT, total_weight_eq_prod_inv,
      ENNReal.ofReal_sum_of_nonneg fun j _ => coordinate_mean_nonneg hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [coordinateMean, ENNReal.ofReal_mul (by positivity),
      ofReal_div_one_sub_eq_mul_inv (coordinate_ratio_lt_one hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end ArithmeticCore.AuxiliaryPolynomials
