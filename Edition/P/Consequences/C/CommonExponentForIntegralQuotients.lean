/- Reading edition
Shows that finitely many algebra elements whose powers divided by a fixed scalar are
individually integral admit a common positive exponent with that property.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2

theorem exists_common_integral_pow_div {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) {ι : Type} [Finite ι] (y : ι → K) (hy : ∀ i, y i ∈ A) (s : K)
    (h : ∀ i, ∃ N : ℕ, 0 < N ∧ IsIntegral A (y i ^ N / s)) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, IsIntegral A (y i ^ N / s) := by
  classical
  choose N _ hN using h
  have := Fintype.ofFinite ι
  refine ⟨1 + ∑ i, N i, by omega, fun i => ?_⟩
  have hle : N i ≤ 1 + ∑ j, N j :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  have hyA : IsIntegral A (y i) := by
    simpa using isIntegral_algebraMap (R := A) (A := K) (x := ⟨y i, hy i⟩)
  rw [← pow_sub_mul_pow (y i) hle, mul_div_assoc]
  exact (hyA.pow _).mul (hN i)

end ArithmeticResults.GeneratedCotangent2
