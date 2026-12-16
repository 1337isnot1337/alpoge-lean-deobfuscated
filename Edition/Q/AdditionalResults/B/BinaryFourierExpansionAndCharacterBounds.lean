/- Reading edition
Proves real Walsh orthogonality, expansion, and autocorrelation on BinaryVector k,
and for k ≤ a * a gives 4 ^ a vectors with Walsh sum ≤ 4 ^ a / 2 for all ξ ≠ 0.
-/

module
public import Q.AdditionalResults.F.FalsePropositionIndicator
public import Q.AdditionalResults.B.BinaryWalshMatrixOrthogonality
public import Q.AdditionalResults.C.ComparatorLayersAndKeyConsistency

@[expose] public section

namespace TensorRestrictions
open Finset

variable {k : ℕ}
lemma walshMatrix_real_orthogonality (x y : BinaryVector k) : ∑ t, walshMatrix ℝ k x t * walshMatrix ℝ k y t = indicator2 (x = y) * 2 ^ k := by
  rw [← walshMatrix_normalized_orthogonality two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [walshMatrix_comm t]; field_simp
lemma walshMatrix_zero_left (x : BinaryVector k) : walshMatrix ℝ k 0 x = 1 := by simp [walshMatrix]
lemma exists_walsh_expansion (f : BinaryVector k → ℝ) : ∃ c : BinaryVector k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * walshMatrix ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * walshMatrix ℝ k ξ v, by simp [walshMatrix_zero_left, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, walshMatrix_comm _ u]
  rw [← sum_indicator_eq_mul_right u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [walshMatrix_comm _ v, walshMatrix_real_orthogonality]; field_simp
lemma conv (c : BinaryVector k → ℝ) (g : BinaryVector k) :
    ∑ u, (∑ ξ, c ξ * walshMatrix ℝ k ξ u) * (∑ ξ, c ξ * walshMatrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * walshMatrix ℝ k ξ g := by
  simp only [sum_mul_sum, walshMatrix_add_right]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => indicator2 (ξ = η) * (2 ^ k * (c ξ * c η * walshMatrix ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← walshMatrix_real_orthogonality, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sum_indicator_eq_mul, sq]

lemma exists_walsh_sum_le_half (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → BinaryVector k, ∀ ξ ≠ 0,
    2 * ∑ p, walshMatrix ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ BinaryVector a × BinaryVector a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : BinaryVector a → BinaryVector a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => walshMatrix ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => indicator2 (w u = 0) * 2 ^ a) fun u _ => by
      rw [← walshMatrix_real_orthogonality]
      refine sum_congr rfl fun v _ => ?_
      simp only [walshMatrix_zero_left, mul_one]
      simp only [walshMatrix, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [boolIndicator_of_false (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [boolIndicator_of_false h0, indicator2_eq_ite]; split_ifs <;> simp

end TensorRestrictions
