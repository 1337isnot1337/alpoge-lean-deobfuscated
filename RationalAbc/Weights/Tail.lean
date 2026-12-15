import RationalAbc.Weights.Geometric

/-!
# An exponential bound for the degree tail

For a fixed threshold g, bound the mass of vectors with pDegree > g by
m yᵍ Z. Fix all coordinates except the first, whose contribution p a is
the same in the degree and in the exponent of y. The admissible a form
a tail of a geometric series. Shifting its starting point extracts yᵍ.

In the remaining levels k = 2,…,m the exponent coefficient drops from
k pᵏ to (k − 1) pᵏ. Comparing the geometric factors costs at most
k/(k − 1) per level. These factors telescope to m, even when m = 1
and there are no remaining levels.
-/

open scoped ENNReal

namespace RationalAbcReading.WeightedCount

-- Project 11 · P.M70114 · lines 8–40
-- Nat.find chooses the least a with g < p a + K. Reindex by adding it.
private theorem geometric_tail_shift {y : ℝ≥0∞} (hy : y ≤ 1) {p : ℕ} (hp : 0 < p) (g K : ℕ) :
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

-- Multiply the comparisons without dividing by any extended-real factor.
private theorem telescoping_product_bound (A B : ℕ → ℝ≥0∞)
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

-- Project 11 · P.M70114 · lines 42–71
-- Separate the first coordinate in both sums.
private theorem levelWeight_cons (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    levelWeight p (Fin.cons a β : Fin (n + 1) → ℕ) =
      p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j := by
  simp only [levelWeight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private theorem pDegree_cons (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    pDegree p (Fin.cons a β : Fin (n + 1) → ℕ) = p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j := by
  simp only [pDegree, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private theorem tsum_multiples (y : ℝ≥0∞) (p : ℕ) : ∑' a : ℕ, y ^ (p * a) = (1 - y ^ p)⁻¹ := by
  simp_rw [pow_mul]
  exact ENNReal.tsum_geometric _

-- The other coordinates contribute degree K and exponent S = K + D.
-- Natural subtraction gives (g − K) + S ≥ g + D even when K > g.
private theorem first_coordinate_tail {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p)
    {g K D S : ℕ} (hS : S = K + D) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0) ≤ y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by
  calc ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0)
        = (∑' a : ℕ, if g < p * a + K then y ^ (p * a) else 0) * y ^ S := by
          rw [← ENNReal.tsum_mul_right]
          congr 1
          funext a
          split_ifs <;> simp [pow_add]
    _ ≤ (y ^ (g - K) * ∑' a : ℕ, y ^ (p * a)) * y ^ S :=
          mul_le_mul_left (geometric_tail_shift hy.le hp g K) _
    _ = (1 - y ^ p)⁻¹ * y ^ (g - K + S) := by rw [tsum_multiples, pow_add]; ring
    _ ≤ (1 - y ^ p)⁻¹ * y ^ (g + D) :=
          mul_le_mul_right (pow_le_pow_of_le_one zero_le hy.le (by omega)) _
    _ = y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by rw [pow_add]; ring

-- Project 11 · P.M70114 · lines 73–87
-- Apply the scaled geometric comparison and cancel the common power p^(j+2).
private theorem adjacent_factor_bound {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ ≤
      ((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := by
  have hc : 0 < (j + 1) * p ^ (j + 2) := by positivity
  have hle : (j + 1) * p ^ (j + 2) ≤ (j + 2) * p ^ (j + 2) := Nat.mul_le_mul_right _ (by omega)
  have h := scaled_inv_one_sub_pow_mono hy hc hle
  have hPowerNe : ((p ^ (j + 2) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine (ENNReal.mul_le_mul_iff_right hPowerNe (ENNReal.natCast_ne_top _)).mp ?_
  calc ((p ^ (j + 2) : ℕ) : ℝ≥0∞) * (((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
        = (((j + 1) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ := by
          push_cast; ring
    _ ≤ (((j + 2) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := h
    _ = ((p ^ (j + 2) : ℕ) : ℝ≥0∞) *
          (((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) := by
          push_cast; ring

-- Project 11 · P.M70114 · lines 89–118
private theorem tail_bound_succ {p : ℕ} (hp : 0 < p) {y : ℝ≥0∞} (hy : y < 1) (n g : ℕ) :
    ∑' α : Fin (n + 1) → ℕ, (if g < pDegree p α then y ^ levelWeight p α else 0) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ levelWeight p α := by
  -- Keep the original product so it can be restored after telescoping.
  have hPartition : ∑' α : Fin (n + 1) → ℕ, y ^ levelWeight p α =
      (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹ := by
    rw [tsum_fin_cons]
    simp_rw [levelWeight_cons, pow_add, ENNReal.tsum_mul_right, tsum_multiples, ENNReal.tsum_mul_left]
    rw [tsum_weight_eq_prod]
  -- Sum first over the leading coordinate, with the remaining vector β fixed.
  rw [tsum_fin_cons]
  simp_rw [pDegree_cons, levelWeight_cons]
  calc ∑' β : Fin n → ℕ, ∑' a : ℕ, (if g < p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j
          then y ^ (p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j) else 0)
        ≤ ∑' β : Fin n → ℕ,
          y ^ g * (1 - y ^ p)⁻¹ * y ^ (∑ j : Fin n, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 2) * β j) :=
        ENNReal.tsum_le_tsum fun β => first_coordinate_tail hy hp (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring)
    _ = y ^ g * (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 2)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, tsum_weight_eq_prod]
    _ ≤ y ^ g * (1 - y ^ p)⁻¹ *
          (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹) :=
        mul_le_mul_right (telescoping_product_bound (fun j => (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
          (fun j => (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) (adjacent_factor_bound hy hp) n) _
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ levelWeight p α := by
        rw [hPartition]; ring

-- The assumption m ≥ 1 gives precisely the coordinate needed for the shift.
theorem tail_bound : TailBound := by
  intro p m g T hp hT hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact tail_bound_succ (by omega) (weightBase_lt_one hp hT) n g

end RationalAbcReading.WeightedCount
