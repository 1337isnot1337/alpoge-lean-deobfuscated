/- Reading edition
Separates the first coordinate and compares successive geometric factors to bound the
weighted tail above g by m times the ratio raised to g times total weight.
-/

import P.AuxiliaryPolynomials.M.MultiindexGeometricSeriesFactorization
import Q.AdditionalResults.G.GeometricSeriesMassBounds

open scoped ENNReal

namespace ArithmeticCore.AuxiliaryPolynomials

private theorem geometric_tail_le_shifted_sum {y : ℝ≥0∞} (hy : y ≤ 1) {p : ℕ} (hp : 0 < p) (g K : ℕ) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a) else 0) ≤ y ^ (g - K) * ∑' a : ℕ, y ^ (p * a) := by
  have hex : ∃ a, g < p * a + K := ⟨g + 1, by nlinarith⟩
  have hspec : g < p * Nat.find hex + K := Nat.find_spec hex
  have hsupp : (Function.support fun a : ℕ => if g < p * a + K then y ^ (p * a) else 0) ⊆
      Set.range (· + Nat.find hex) := by
    intro a ha
    have hga : g < p * a + K := by
      by_contra h
      exact ha (by simp [h])
    exact ⟨a - Nat.find hex, Nat.sub_add_cancel (Nat.find_min' hex hga)⟩
  rw [← (add_left_injective (Nat.find hex)).tsum_eq hsupp, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs
  · rw [← pow_add]
    refine pow_le_pow_of_le_one zero_le hy ?_
    rw [mul_add]
    omega
  · exact zero_le

private theorem prod_le_of_succ_ratio (A B : ℕ → ℝ≥0∞)
    (h : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * A j ≤ ((j + 2 : ℕ) : ℝ≥0∞) * B j) (n : ℕ) :
    ∏ j : Fin n, A j ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, B j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc (∏ j : Fin n, A j) * A n ≤ (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, B j) * A n :=
          mul_le_mul_left ih _
      _ = (∏ j : Fin n, B j) * (((n + 1 : ℕ) : ℝ≥0∞) * A n) := by ring
      _ ≤ (∏ j : Fin n, B j) * (((n + 2 : ℕ) : ℝ≥0∞) * B n) := mul_le_mul_right (h n) _
      _ = ((n + 1 + 1 : ℕ) : ℝ≥0∞) * ((∏ j : Fin n, B j) * B n) := by push_cast; ring

private theorem tailLevelWeightedDegree_cons (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    tailLevelWeightedDegree p (Fin.cons a β : Fin (n + 1) → ℕ) =
      p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j := by
  simp only [tailLevelWeightedDegree, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private theorem tailSlotDegree_cons (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    tailSlotDegree p (Fin.cons a β : Fin (n + 1) → ℕ) = p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j := by
  simp only [tailSlotDegree, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private theorem tsum_pow_mul_eq_inv_one_sub (y : ℝ≥0∞) (p : ℕ) : ∑' a : ℕ, y ^ (p * a) = (1 - y ^ p)⁻¹ := by
  simp_rw [pow_mul]
  exact ENNReal.tsum_geometric _

private theorem shifted_geometric_tail_le {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p)
    {g K D S : ℕ} (hS : S = K + D) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0) ≤ y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by
  calc ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0)
        = (∑' a : ℕ, if g < p * a + K then y ^ (p * a) else 0) * y ^ S := by
          rw [← ENNReal.tsum_mul_right]
          congr 1
          funext a
          split_ifs <;> simp [pow_add]
    _ ≤ (y ^ (g - K) * ∑' a : ℕ, y ^ (p * a)) * y ^ S :=
          mul_le_mul_left (geometric_tail_le_shifted_sum hy.le hp g K) _
    _ = (1 - y ^ p)⁻¹ * y ^ (g - K + S) := by rw [tsum_pow_mul_eq_inv_one_sub, pow_add]; ring
    _ ≤ (1 - y ^ p)⁻¹ * y ^ (g + D) :=
          mul_le_mul_right (pow_le_pow_of_le_one zero_le hy.le (by omega)) _
    _ = y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by rw [pow_add]; ring

private theorem scaled_geometric_factor_le_succ {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ ≤
      ((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := by
  have hc : 0 < (j + 1) * p ^ (j + 2) := by positivity
  have hle : (j + 1) * p ^ (j + 2) ≤ (j + 2) * p ^ (j + 2) := Nat.mul_le_mul_right _ (by omega)
  have h := WittAuxiliary.mul_inv_one_sub_pow_mono hy hc hle
  have hPowNeZero : ((p ^ (j + 2) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine (ENNReal.mul_le_mul_iff_right hPowNeZero (ENNReal.natCast_ne_top _)).mp ?_
  calc ((p ^ (j + 2) : ℕ) : ℝ≥0∞) * (((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
        = (((j + 1) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ := by
          push_cast; ring
    _ ≤ (((j + 2) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := h
    _ = ((p ^ (j + 2) : ℕ) : ℝ≥0∞) *
          (((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) := by
          push_cast; ring

private theorem multiindex_geometric_tail_le {p : ℕ} (hp : 0 < p) {y : ℝ≥0∞} (hy : y < 1) (n g : ℕ) :
    ∑' α : Fin (n + 1) → ℕ, (if g < tailSlotDegree p α then y ^ tailLevelWeightedDegree p α else 0) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ tailLevelWeightedDegree p α := by
  have hTsumEq : ∑' α : Fin (n + 1) → ℕ, y ^ tailLevelWeightedDegree p α =
      (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹ := by
    rw [tsum_fin_succ_cons]
    simp_rw [tailLevelWeightedDegree_cons, pow_add, ENNReal.tsum_mul_right, tsum_pow_mul_eq_inv_one_sub, ENNReal.tsum_mul_left]
    rw [tsum_weighted_pow_eq_prod_inv]
  rw [tsum_fin_succ_cons]
  simp_rw [tailSlotDegree_cons, tailLevelWeightedDegree_cons]
  calc ∑' β : Fin n → ℕ, ∑' a : ℕ, (if g < p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j
          then y ^ (p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j) else 0)
        ≤ ∑' β : Fin n → ℕ,
          y ^ g * (1 - y ^ p)⁻¹ * y ^ (∑ j : Fin n, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 2) * β j) :=
        ENNReal.tsum_le_tsum fun β => shifted_geometric_tail_le hy hp (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring)
    _ = y ^ g * (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 2)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, tsum_weighted_pow_eq_prod_inv]
    _ ≤ y ^ g * (1 - y ^ p)⁻¹ *
          (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹) :=
        mul_le_mul_right (prod_le_of_succ_ratio (fun j => (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
          (fun j => (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) (scaled_geometric_factor_le_succ hy hp) n) _
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ tailLevelWeightedDegree p α := by
        rw [hTsumEq]; ring

theorem tailEstimate : tailWeightEstimate := by
  intro p m g T hp hT hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact multiindex_geometric_tail_le (by omega) (geometric_ratio_lt_one hp hT) n g

end ArithmeticCore.AuxiliaryPolynomials
