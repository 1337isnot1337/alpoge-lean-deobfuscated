/- Reading edition
Proves that for coprime A and B with deg A equal to δ, the polynomials Xʳ·Aⁱ·Bⁿ⁻¹⁻ⁱ with r
below δ are linearly independent. It uses a range-splitting identity and induction on n.
-/

module
public import P.PrimeCoordinates.P.PolynomialPairVanishingScores

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section

namespace ZetaTheory.WeightedSupport2.CoprimePowerIndependence

variable {K : Type} [Field K]

theorem sum_range_succ_pow_split (A B : K[X]) (c : ℕ → K) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), C (c i) * A ^ i * B ^ (n + 1 - 1 - i)
      = C (c 0) * B ^ n + A * ∑ i ∈ Finset.range n, C (c (i + 1)) * A ^ i * B ^ (n - 1 - i) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm (C (c 0) * B ^ n)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega, pow_succ]
    ring
  · simp

theorem coeff_sum_range_C_mul_X_pow (a : ℕ → K) (δ m : ℕ) :
    (∑ r ∈ Finset.range δ, C (a r) * X ^ r).coeff m = if m < δ then a m else 0 := by
  simp [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]

theorem coeffs_eq_zero_of_sum_eq_zero {A B : K[X]} (hAB : IsCoprime A B) {δ : ℕ} (hA : A.natDegree = δ)
    (hδ : 1 ≤ δ) : ∀ (n : ℕ) (c : ℕ → ℕ → K),
      ∑ r ∈ Finset.range δ, X ^ r * ∑ i ∈ Finset.range n, C (c r i) * A ^ i * B ^ (n - 1 - i) = 0 →
      ∀ r < δ, ∀ i < n, c r i = 0 := by
  have hANeZero : A ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hA
    omega
  intro n
  induction n with
  | zero => intro c _ r _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro c h
    have key : (∑ r ∈ Finset.range δ, X ^ r *
        ∑ i ∈ Finset.range (n + 1), C (c r i) * A ^ i * B ^ (n + 1 - 1 - i))
        = B ^ n * ∑ r ∈ Finset.range δ, C (c r 0) * X ^ r
          + A * ∑ r ∈ Finset.range δ, X ^ r *
            ∑ i ∈ Finset.range n, C (c r (i + 1)) * A ^ i * B ^ (n - 1 - i) := by
      calc _ = ∑ r ∈ Finset.range δ, (B ^ n * (C (c r 0) * X ^ r) + A * (X ^ r *
            ∑ i ∈ Finset.range n, C (c r (i + 1)) * A ^ i * B ^ (n - 1 - i))) :=
            Finset.sum_congr rfl fun r _ => by rw [sum_range_succ_pow_split A B (c r) n]; ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [key] at h
    have hdvd : A ∣ B ^ n * ∑ r ∈ Finset.range δ, C (c r 0) * X ^ r :=
      ⟨-(∑ r ∈ Finset.range δ, X ^ r *
        ∑ i ∈ Finset.range n, C (c r (i + 1)) * A ^ i * B ^ (n - 1 - i)), by linear_combination h⟩
    have hP : (∑ r ∈ Finset.range δ, C (c r 0) * X ^ r) = 0 := by
      refine Polynomial.eq_zero_of_dvd_of_degree_lt (hAB.pow_right.dvd_of_dvd_mul_left hdvd) ?_
      rw [Polynomial.degree_eq_natDegree hANeZero, hA, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sum_range_C_mul_X_pow (fun r => c r 0) δ m, if_neg (by omega)]
    have h0 : ∀ r < δ, c r 0 = 0 := fun r hr => by
      have := coeff_sum_range_C_mul_X_pow (fun r => c r 0) δ r
      rw [hP, coeff_zero, if_pos hr] at this
      exact this.symm
    rw [hP, mul_zero, zero_add] at h
    have hQ := (mul_eq_zero.mp h).resolve_left hANeZero
    intro r hr i hi
    cases i with
    | zero => exact h0 r hr
    | succ j => exact ih (fun r j => c r (j + 1)) hQ r hr j (by omega)

end ZetaTheory.WeightedSupport2.CoprimePowerIndependence

namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {K : Type} [Field K]

theorem pullback_coeffs_eq_zero {F G : K[X]} (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) {n : ℕ}
    (c : Fin (pairDegree F G) → Fin n → K)
    (h : ∑ r : Fin (pairDegree F G), X ^ (r : ℕ) * ∑ i : Fin n, C (c r i) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0) : c = 0 := by
  let c' : ℕ → ℕ → K := fun r i =>
    if hr : r < pairDegree F G then if hi : i < n then c ⟨r, hr⟩ ⟨i, hi⟩ else 0 else 0
  have hc' : ∀ (r : Fin (pairDegree F G)) (i : Fin n), c' r i = c r i := fun r i => by simp [c']
  have h' : ∑ r ∈ Finset.range (pairDegree F G), X ^ r *
      ∑ i ∈ Finset.range n, C (c' r i) * G ^ i * F ^ (n - 1 - i) = 0 := by
    simp only [Finset.sum_range, hc']
    exact h
  suffices hz : ∀ r < pairDegree F G, ∀ i < n, c' r i = 0 by
    funext r i
    rw [← hc']
    exact hz r r.isLt i i.isLt
  rcases le_total F.natDegree G.natDegree with hle | hle
  · have hG : G.natDegree = pairDegree F G := (max_eq_right hle).symm
    exact CoprimePowerIndependence.coeffs_eq_zero_of_sum_eq_zero hFG.symm hG hδ n c' h'
  · have hF : F.natDegree = pairDegree F G := (max_eq_left hle).symm
    have h'' : ∑ r ∈ Finset.range (pairDegree F G), X ^ r *
        ∑ j ∈ Finset.range n, C (c' r (n - 1 - j)) * F ^ j * G ^ (n - 1 - j) = 0 := by
      rw [← h']
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show n - 1 - (n - 1 - j) = j by omega]
      ring
    intro r hr i hi
    have := CoprimePowerIndependence.coeffs_eq_zero_of_sum_eq_zero hFG hF hδ n (fun r j => c' r (n - 1 - j)) h'' r hr
      (n - 1 - i) (by omega)
    rwa [show n - 1 - (n - 1 - i) = i by omega] at this

end ZetaTheory.WeightedSupport2
