/- Reading edition
Derives real Walsh expansions and an autocorrelation formula, then constructs a family of
binary vectors with bounded sums for every nontrivial Walsh character.
-/

module
public import Q.Analytic.F.FalseIndicatorVanishes
public import Q.Analytic.B.BinaryWalshMatrixOrthogonality
public import Q.Analytic.C.ComparatorLayersAndKeyConsistency

@[expose] public section

namespace TensorRestrictions
open Finset

variable {k : ℕ}
lemma sum_walsh_mul_walsh (x y : BinaryVector k) : ∑ t, walshMatrix ℝ k x t * walshMatrix ℝ k y t = indicator2 (x = y) * 2 ^ k := by
  rw [← walshMatrix_normalized_orthogonality two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ => by rw [walshMatrix_comm t y]; field_simp
lemma walshMatrix_zero_left (x : BinaryVector k) : walshMatrix ℝ k 0 x = 1 := by
  simp [walshMatrix]
lemma exists_walsh_expansion (f : BinaryVector k → ℝ) : ∃ c : BinaryVector k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * walshMatrix ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v * ((2 ^ k)⁻¹ * walshMatrix ℝ k v ξ), by
    rw [sum_mul]; simp [walshMatrix_comm _ 0, walshMatrix_zero_left], fun u => ?_⟩
  rw [← sum_indicator_eq_mul_right u f]
  simp only [← walshMatrix_normalized_orthogonality (K := ℝ) two_ne_zero, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma conv (c : BinaryVector k → ℝ) (g : BinaryVector k) :
    ∑ u, (∑ ξ, c ξ * walshMatrix ℝ k ξ u) * (∑ ξ, c ξ * walshMatrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * walshMatrix ℝ k ξ g := by
  have h ξ η : ∑ u, c ξ * walshMatrix ℝ k ξ u * (c η * (walshMatrix ℝ k η u * walshMatrix ℝ k η g)) =
      indicator2 (ξ = η) * (2 ^ k * (c ξ * c η * walshMatrix ℝ k η g)) := by
    rw [← mul_assoc, ← sum_walsh_mul_walsh, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  simp only [sum_mul_sum, walshMatrix_add_right]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ξ _ => by rw [sum_comm]; simp only [h, sum_indicator_eq_mul]; ring

lemma exists_walsh_sum_le_half (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → BinaryVector k, ∀ ξ ≠ 0,
    2 * ∑ p, walshMatrix ℝ k ξ (g p) ≤ 4 ^ a := by
  have e : Fin k ↪ Fin a × Fin a := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  have E : Fin (4 ^ a) ≃ BinaryVector a × BinaryVector a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (E p).1 (e s).1 * (E p).2 (e s).2, fun ξ hξ => ?_⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  let w : BinaryVector a → BinaryVector a := fun u j => ∑ i, u i * ∑ t, if e t = (i, j) then ξ t else 0
  let δ : BinaryVector a := Pi.single (e s).1 1
  have hw u : w (u + δ) (e s).2 = w u (e s).2 + ξ s := by
    simp [w, δ, add_mul, sum_add_distrib, Pi.single_apply]
  have hg u v : walshMatrix ℝ k ξ (fun t => u (e t).1 * v (e t).2) = walshMatrix ℝ a (w u) v := by
    simp only [walshMatrix, w, mul_sum, sum_mul]
    rw [sum_comm, ← Fintype.sum_prod_type', sum_comm]
    simp [mul_ite, ite_mul, mul_comm, mul_left_comm]
  have hp u : indicator2 (w u = 0) + indicator2 (w (u + δ) = 0) ≤ (1 : ℝ) := by
    by_cases h0 : w u = 0 <;> by_cases h1 : w (u + δ) = 0 <;> simp [h0, h1]
    exact (hs (by simpa [h0, h1] using (hw u).symm)).elim
  have hS : 2 * ∑ u, (indicator2 (w u = 0) : ℝ) ≤ 2 ^ a := by
    have := Fintype.sum_equiv (Equiv.addRight δ) (fun u => (indicator2 (w (u + δ) = 0) : ℝ))
      (fun u => indicator2 (w u = 0)) fun _ => rfl
    calc _ = ∑ u, (indicator2 (w u = 0) + indicator2 (w (u + δ) = 0)) := by
          rw [sum_add_distrib, this]; ring
      _ ≤ ∑ _u : BinaryVector a, 1 := sum_le_sum fun u _ => hp u
      _ = 2 ^ a := by simp
  rw [E.sum_comp fun q => walshMatrix ℝ k ξ fun t => q.1 (e t).1 * q.2 (e t).2, Fintype.sum_prod_type]
  have hWalshRowSum u : ∑ v, walshMatrix ℝ a (w u) v = indicator2 (w u = 0) * 2 ^ a := by simpa [walshMatrix_zero_left] using sum_walsh_mul_walsh (w u) 0
  simp only [hg, hWalshRowSum, ← sum_mul]
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

end TensorRestrictions
