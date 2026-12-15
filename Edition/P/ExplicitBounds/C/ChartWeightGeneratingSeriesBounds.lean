/- Reading edition
Factors the weighted monomial generating series into geometric series and compares
modified weights with the original weights to bound a chart weight tail.
-/

import P.ExplicitBounds.F.FilteredChartWeightsAndWindows
import P.ExplicitBounds.C.ChartWeightSeriesEstimates

noncomputable section

namespace ArithBounds.WeightedMonomials

open scoped ENNReal

variable (p : ℕ)

theorem weight_series_eq_prod_geometric {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← WittAuxiliary.tsum_prod_pow_eq_prod_inv, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [weight_eq_sum_mul2, ← Finset.prod_pow_eq_pow_sum, Finsupp.coe_equivFunOnFinite_symm,
    ← pow_mul, mul_comm]

theorem prod_selected_row_except_last {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n

theorem sum_successor_powers_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∑ j ∈ Finset.range n, p ^ (j + 1) ≤ 2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]

private theorem chart_tail_le_modified_series {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * weightSum2 p (m := m) x
        (fun b => Finsupp.weight (Construction6.wittBlockWeight p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight
          (fun v => Construction6.chartLevelWeight p v + Construction6.wittBlockWeight p i v) b := by
  unfold weightSum2
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => Construction6.chartLevelWeight p v + Construction6.wittBlockWeight p i v) b =
        Finsupp.weight (Construction6.chartLevelWeight p) b +
          Finsupp.weight (Construction6.wittBlockWeight p i) b := by
      simp only [weight_eq_sum_mul2, mul_add, Finset.sum_add_distrib]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (Construction6.wittBlockWeight p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ l * ((2 ^ l)⁻¹ * 2 ^ y) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
        _ = 2 ^ l * (x ^ (l * p ^ m) * 2 ^ y) := by
            rw [mul_comm l, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ 2 ^ l * (x ^ (Finsupp.weight (Construction6.wittBlockWeight p i) b + y * p ^ m) * 2 ^ y) := by
            gcongr 2 ^ l * (?_ * _)
            exact pow_le_pow_of_le_one zero_le hx1 h.le
        _ = 2 ^ l * x ^ Finsupp.weight (Construction6.wittBlockWeight p i) b := by
            rw [pow_add, mul_comm y, pow_mul, hx, ← ENNReal.inv_pow, mul_assoc,
              ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
    rw [hw, pow_add, mul_comm (x ^ _), ← mul_assoc]
    gcongr
  · simp

private theorem modified_weight_series_le {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight
        (fun v => Construction6.chartLevelWeight p v + Construction6.wittBlockWeight p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (Construction6.chartLevelWeight p) b := by
  rw [weight_series_eq_prod_geometric, weight_series_eq_prod_geometric]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (Construction6.chartLevelWeight p v + Construction6.wittBlockWeight p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ Construction6.chartLevelWeight p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · set q := p ^ ((v.2 : ℕ) + 1)
      have hq : 0 < q := pow_pos hp _
      have hg := WittAuxiliary.mul_pow_inv_one_sub_pow_le hx1 (α := ((v.2 : ℕ) + 1) * q) (β := ((v.2 : ℕ) + 2) * q)
        (by positivity) (by positivity)
      have hD : Construction6.wittBlockWeight p i v = q := by simp [Construction6.wittBlockWeight, h.1, q]
      have hW : Construction6.chartLevelWeight p v + Construction6.wittBlockWeight p i v = ((v.2 : ℕ) + 2) * q :=
          by rw [hD]; simp only [Construction6.chartLevelWeight, q]; ring
      simp only [h.1, h.2, and_self, ↓reduceIte, hW]
      have hQCastNeZero : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
      rw [← ENNReal.mul_le_mul_iff_right hQCastNeZero (ENNReal.natCast_ne_top q)]
      push_cast at hg ⊢
      convert hg using 1 <;> simp only [Construction6.chartLevelWeight, q] <;> push_cast <;> ring
    · simp only [h, ↓reduceIte, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac (k : ℕ) : ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  have hProdLe := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_selected_row_except_last i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1))),
    prod_selected_row_except_last i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))] at hProdLe
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac,
    Finset.prod_range_add_one_eq_factorial] at hProdLe
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1)
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ ≤ (n + 1) * (2 * p ^ n) := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (sum_successor_powers_le (by omega) n)
      _ ≤ p ^ (n + 1) := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (p ^ n) hmp]
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := hx ▸ pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top _)]
  calc _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1),
          (1 - x ^ (Construction6.chartLevelWeight p v + Construction6.wittBlockWeight p i v))⁻¹)) := by
        rw [← mul_assoc 2 2⁻¹, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
          Nat.factorial_succ]
        push_cast; ring
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1),
          (1 - x ^ (Construction6.chartLevelWeight p v + Construction6.wittBlockWeight p i v))⁻¹)) := by gcongr
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ Construction6.chartLevelWeight p v)⁻¹) := by
        rw [← mul_assoc (x ^ E), mul_comm (x ^ E)]; gcongr
    _ = _ := by ring

theorem chart_weight_tail_bound (s l : ℕ) (hp : 2 * 2 ^ l ≤ p) {x : ℝ≥0∞} (hx1 : x < 1)
    (hx : x ^ p ^ 2 ^ l = 2⁻¹) (i : Fin s) (y : ℕ) :
    2 ^ y * weightSum2 p (m := 2 ^ l) x
        (fun b => Finsupp.weight (Construction6.wittBlockWeight p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * weightSum2 p (s := s) (m := 2 ^ l) x (fun _ => True) := by
  refine (chart_tail_le_modified_series p hx1.le hx i).trans ?_
  simpa [weightSum2] using modified_weight_series_le p (Nat.two_pow_pos l) hp hx1 hx i

end ArithBounds.WeightedMonomials
