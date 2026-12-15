/- Reading edition
P.M67329 · Why is the diagonal product at most a constant times the determinant?

Take UᵀYU = NᵀDN from ReducedDecompositionExists, which is a hypothesis of this module.
Its i-th diagonal entry is Σₖ Nₖᵢ²dₖ (source lines 51–56).

The terms with k > i vanish because N is upper triangular. For k ≤ i one has Nₖᵢ² ≤ 1.
Applying dₖ ≤ 2dₖ₊₁ repeatedly gives dₖ ≤ 2^(i − k)dᵢ (lines 28–44). So each of the g terms
is at most 2ᵍdᵢ, and the diagonal entry is at most (g + 1)2ᵍdᵢ (lines 57–82).

Multiply over i. Since det N = 1 and (det U)² = 1, the product of the dᵢ is det Y (lines
20–26 and 83–88). The product of the diagonal entries is thus at most
((g + 1)2ᵍ)ᵍ det Y (lines 89–93). The inequality between consecutive dᵢ enters only through
the factor 2ᵍ.

For Y with rows (2, 1) and (1, 2) take N₀₁ = 1/2 and d = (2, 3/2). The second diagonal entry
is 2/4 + 3/2 = 2. The diagonal product is 4, the determinant 3 and the bound 144 · 3.

P.M37766 needs only that some U satisfies this bound. The minimizer of P.M76377 then
satisfies it as well.
-/

module

public import P.AdditionalResults.D.DiagonalProductMinimizers

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PolynomialHeightBounds.levelReduction2

open Matrix

theorem det_intCast {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  rw [show U.map ((↑) : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix U from rfl, ← RingHom.map_det]
  rfl

theorem det_congr_of_isUnit {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (Y : Matrix (Fin g) (Fin g) ℝ) :
    (congr U Y).det = Y.det := by
  have h : (U.det : ℝ) * U.det = 1 := by
    rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> norm_num
  rw [congr, det_mul, det_mul, det_transpose, det_intCast]
  calc (U.det : ℝ) * Y.det * U.det = ((U.det : ℝ) * U.det) * Y.det := by ring
    _ = Y.det := by rw [h, one_mul]

theorem le_two_pow_mul_of_chain {g : ℕ} {d : Fin g → ℝ} (hd : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) :
    ∀ n : ℕ, ∀ k i : Fin g, (k : ℕ) + n = i → d k ≤ 2 ^ n * d i := by
  intro n
  induction n with
  | zero =>
    intro k i h
    have : k = i := Fin.ext (by simpa using h)
    simp [this]
  | succ n ih =>
    intro k i h
    have hkSucc : (k : ℕ) + 1 < g := by have := i.isLt; omega
    set k' : Fin g := ⟨(k : ℕ) + 1, hkSucc⟩
    have h1 := hd k k' rfl
    have h2 := ih k' i (by simp [k']; omega)
    calc d k ≤ 2 * d k' := h1
      _ ≤ 2 * (2 ^ n * d i) := by linarith
      _ = 2 ^ (n + 1) * d i := by ring

theorem exists_diagonal_product_le_of_reduction (h : ReducedDecompositionExists) {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      diagProduct U Y ≤ (((g : ℝ) + 1) * 2 ^ g) ^ g * Y.det := by
  obtain ⟨U, hU, N, d, hN1, hNUpper, hNh, hWeightPos, hDistLe, hc⟩ := h g Y hY
  refine ⟨U, hU, ?_⟩
  have hentry : ∀ i, congr U Y i i = ∑ k, N k i ^ 2 * d k := by
    intro i
    rw [hc, mul_apply]
    simp only [mul_diagonal, transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hNdBound : ∀ i k, N k i ^ 2 * d k ≤ 2 ^ g * d i := by
    intro i k
    rcases lt_or_ge i k with hik | hki
    · rw [hNUpper k i hik]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact mul_nonneg (by positivity) (hWeightPos i).le
    · have hsq : N k i ^ 2 ≤ 1 := by
        rcases eq_or_lt_of_le hki with hEq | hlt
        · rw [hEq, hN1]; norm_num
        · have := hNh k i hlt
          have h0 : 0 ≤ |N k i| := abs_nonneg _
          rw [← sq_abs]; nlinarith
      have hch := le_two_pow_mul_of_chain hDistLe ((i : ℕ) - k) k i (by have : (k : ℕ) ≤ i := hki; omega)
      have hPowLe : (2 : ℝ) ^ ((i : ℕ) - k) ≤ 2 ^ g :=
        pow_le_pow_right₀ (by norm_num) (by have := i.isLt; omega)
      have hdk := (hWeightPos k).le
      calc N k i ^ 2 * d k ≤ 1 * d k := mul_le_mul_of_nonneg_right hsq hdk
        _ ≤ 2 ^ ((i : ℕ) - k) * d i := by linarith
        _ ≤ 2 ^ g * d i := mul_le_mul_of_nonneg_right hPowLe (hWeightPos i).le
  have hdiag : ∀ i, congr U Y i i ≤ ((g : ℝ) + 1) * 2 ^ g * d i := by
    intro i
    rw [hentry]
    calc ∑ k, N k i ^ 2 * d k ≤ ∑ _k : Fin g, 2 ^ g * d i := Finset.sum_le_sum fun k _ => hNdBound i k
      _ = (g : ℝ) * (2 ^ g * d i) := by simp
      _ ≤ ((g : ℝ) + 1) * 2 ^ g * d i := by
        have : 0 ≤ 2 ^ g * d i := mul_nonneg (by positivity) (hWeightPos i).le
        nlinarith
  have hNDet : N.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j hij => hNUpper i j hij)]
    simp [hN1]
  have hYDet : Y.det = ∏ i, d i := by
    rw [← det_congr_of_isUnit hU Y, hc, det_mul, det_mul, det_transpose, hNDet, det_diagonal]
    ring
  rw [diagProduct, hYDet]
  calc ∏ i, congr U Y i i ≤ ∏ i, (((g : ℝ) + 1) * 2 ^ g * d i) :=
        Finset.prod_le_prod₀ (fun i _ => (congr_diag_pos hY hU i).le) (fun i _ => hdiag i)
    _ = (((g : ℝ) + 1) * 2 ^ g) ^ g * ∏ i, d i := by
        rw [Finset.prod_mul_distrib]; simp

end PolynomialHeightBounds.levelReduction2
