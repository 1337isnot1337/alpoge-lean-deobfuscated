import Mathlib.Analysis.SpecificLimits.Normed
import RationalAbc.Weights.Geometric

/-!
# The mean degree and the harmonic sum

Give the vector α mass y^(levelWeight p α), with y = exp(−1/(T pᵐ)).
After division by the partition sum Z, coordinate j has a geometric
distribution with ratio r = y^(k pᵏ), where k = j + 1. Its contribution
to the mean degree is pᵏ r / (1 − r).

Put x = k pᵏ/(T pᵐ). The elementary bound exp(−x) ≥ 1 − x gives
r / (1 − r) ≥ 1/x − 1. The main terms sum to T pᵐ Hₘ and the errors
sum to at most 2 pᵐ. This is the source of the −2 in HarmonicBalance.
-/

open scoped ENNReal
open Finset

namespace RationalAbcReading.WeightedCount

-- Project 11 · P.M96790 · lines 9–36
theorem inv_one_sub_eq_ofReal {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  simpa using inv_one_sub_pow_eq_ofReal hr one_pos

theorem ofReal_geometric_mean {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [inv_one_sub_eq_ofReal hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

-- Move to ℝ to use the first moment of the geometric series, then transfer back.
theorem tsum_geometric_first_moment {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have hrFinite : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := toReal_lt_one hr
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hTerm : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal hrFinite]
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, inv_one_sub_eq_ofReal hr,
    ← ENNReal.ofReal_toReal hrFinite, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

-- Project 11 · P.M96790 · lines 38–71
-- Only the j-th coordinate carries the extra factor a j. The other
-- coordinates contribute their usual geometric sums.
theorem tsum_coordinate_moment {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [tsum_prod_coordinates n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases hvj : v = j
    · subst hvj
      simp [tsum_geometric_first_moment (hr v)]
    · simp [hvj, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

-- The two real inequalities below bound the main term and the error separately.
theorem geometric_mean_lower {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith

theorem sum_powers_le_twice_last {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ p ^ m)]

-- Project 11 · P.M96790 · lines 73–107
-- These ratios depend on the level and on the common scale T pᵐ.
private noncomputable def levelRatio (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ≥0∞ :=
  weightBase p m T ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1))

private noncomputable def meanContribution (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ :=
  (p : ℝ) ^ ((j : ℕ) + 1) * ((levelRatio p m T j).toReal / (1 - (levelRatio p m T j).toReal))

private theorem levelRatio_lt_one {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    levelRatio p m T j < 1 :=
  pow_lt_one₀ zero_le (weightBase_lt_one hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'

private theorem partitionSum_eq_prod (p m : ℕ) (T : ℝ) :
    partitionSum p m T = ∏ j, (1 - levelRatio p m T j)⁻¹ :=
  tsum_weight_eq_prod _ fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)

-- Expand the degree as a finite sum before taking the first moment.
private theorem degree_moment_eq_sum {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (pDegree p α : ℝ≥0∞) * weightBase p m T ^ levelWeight p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        (levelRatio p m T j * (1 - levelRatio p m T j)⁻¹) *
        ∏ v, (1 - levelRatio p m T v)⁻¹ := by
  have hFactor : ∀ α : Fin m → ℕ, weightBase p m T ^ levelWeight p α = ∏ j, levelRatio p m T j ^ α j := by
    intro α
    simp only [levelWeight, levelRatio, ← pow_mul, prod_pow_eq_pow_sum]
  have hExpand : ∀ α : Fin m → ℕ, (pDegree p α : ℝ≥0∞) * weightBase p m T ^ levelWeight p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, levelRatio p m T v ^ α v) := by
    intro α
    rw [hFactor, pDegree, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [hExpand]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, tsum_coordinate_moment _ (levelRatio_lt_one hp hT) j]
  ring

-- Project 11 · P.M96790 · lines 109–143
private theorem meanContribution_nonneg {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    0 ≤ meanContribution p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (toReal_lt_one (levelRatio_lt_one hp hT j)).le))

private theorem levelRatio_toReal (p m : ℕ) (T : ℝ) (j : Fin m) :
    (levelRatio p m T j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
  simp only [levelRatio, weightBase, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

-- Multiplication by pᵏ cancels the pᵏ in x and leaves a harmonic term.
private theorem meanContribution_lower {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤ meanContribution p m T j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
  have h := mul_le_mul_of_nonneg_left (geometric_mean_lower hx0)
    (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
  rw [meanContribution, levelRatio_toReal]
  refine le_of_eq_of_le ?_ h
  field_simp

-- Change the index set from Fin m to range m to recognize Hₘ.
private theorem total_mean_lower {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    p ^ m * (T * (harmonic m : ℝ) - 2) ≤ ∑ j, meanContribution p m T j := by
  have hSum := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => meanContribution_lower hp hT j
  have hrange : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have hHarmonic : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have hPowers := sum_powers_le_twice_last (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, hHarmonic] at hSum
  linarith

-- Project 11 · P.M96790 · lines 145–160
-- Use the product formula to prove 0 < Z < ∞. The witness μ is the
-- sum of the individual mean contributions.
theorem mean_lower_bound : MeanLowerBound := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, meanContribution p m T j, sum_nonneg fun j _ => meanContribution_nonneg hp hT j,
    total_mean_lower hp hT, ?_⟩
  · rw [partitionSum_eq_prod]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [partitionSum_eq_prod]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (levelRatio_lt_one hp hT j)).ne'
  · rw [degree_moment_eq_sum hp hT, partitionSum_eq_prod,
      ENNReal.ofReal_sum_of_nonneg fun j _ => meanContribution_nonneg hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [meanContribution, ENNReal.ofReal_mul (by positivity),
      ofReal_geometric_mean (levelRatio_lt_one hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end RationalAbcReading.WeightedCount
