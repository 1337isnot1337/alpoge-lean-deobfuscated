/- Reading edition
For an ideal closed under homogeneous components, proves that a homogeneous G in the ideal
plus (X c − 1) satisfies X cᴺ·G ∈ ideal for some N, using components of products X c·H.
-/

module
public import P.AbelianHeights.G.GoodBaseChangeReductionSteps

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial Finset

variable {T ι : Type} [CommRing T]

private theorem homogeneousComponent_succ_X_mul (c : ι) (k : ℕ) (H : MvPolynomial ι T) :
    homogeneousComponent (k + 1) (X c * H) = X c * homogeneousComponent k H := by
  induction H using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [X, monomial_mul_monomial, one_mul,
      homogeneousComponent_of_mem (isHomogeneous_monomial r rfl),
      homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
    simp only [map_add, Finsupp.degree_single]
    split_ifs <;> first | omega | simp [monomial_mul_monomial, add_comm]
  | add p q hp hq => simp [mul_add, hp, hq]

private theorem homogeneousComponent_zero_X_mul (c : ι) (H : MvPolynomial ι T) :
    homogeneousComponent 0 (X c * H) = 0 := by
  rw [homogeneousComponent_zero, ← constantCoeff_eq, map_mul, constantCoeff_X, zero_mul,
    map_zero]

theorem exists_pow_X_mul_mem_of_mem_sup : HomogeneousDehomogenizationSaturation := by
  intro T ι _ 𝔟 c d G elem hG hmem
  obtain ⟨A, hA, z, hz, rfl⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  set G := A + H * (X c - 1) with hGEq2
  have hcomp (k : ℕ) : homogeneousComponent k G =
      homogeneousComponent k A + homogeneousComponent k (X c * H) - homogeneousComponent k H := by
    rw [hGEq2, mul_sub, mul_one, mul_comm, map_add, map_sub]
    ring
  have key (k : ℕ) : homogeneousComponent k H +
      ∑ j ∈ range (k + 1), X c ^ j * homogeneousComponent (k - j) G ∈ 𝔟 := by
    induction k with
    | zero =>
      convert elem A hA 0 using 1
      rw [sum_range_one, pow_zero, one_mul, hcomp 0, homogeneousComponent_zero_X_mul]
      ring
    | succ k ih =>
      convert 𝔟.add_mem (elem A hA (k + 1)) (𝔟.mul_mem_left (X c) ih) using 1
      rw [sum_range_succ', Nat.sub_zero, pow_zero, one_mul, hcomp (k + 1),
        homogeneousComponent_succ_X_mul, mul_add, mul_sum]
      simp only [Nat.add_sub_add_right, pow_succ', mul_assoc]
      ring
  refine ⟨H.totalDegree + 1, ?_⟩
  have hk := key (d + (H.totalDegree + 1))
  rwa [homogeneousComponent_eq_zero _ _ (by omega), zero_add,
    sum_eq_single (H.totalDegree + 1), Nat.add_sub_cancel, homogeneousComponent_eq_self hG]
    at hk
  · intro j hj hjCond
    have hd : d + (H.totalDegree + 1) - j ≠ d := by
      rw [mem_range] at hj
      omega
    simp [homogeneousComponent_of_mem hG, hd]
  · intro h
    simp at h

end ArithmeticCore.AbelianHeights2.LogChartPatching
