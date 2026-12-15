/- Reading edition
Shows that for a monotone multiplicative real-indexed filtration of submodules, evaluating
a polynomial whose monomials have weighted degree at most γ lands in the γ filtration
piece.
-/

import Mathlib

section

namespace ArithBounds.WeightedFiltration2

theorem aeval_mem_filtration_of_weight_le {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (F : ℝ → Submodule K R) (hF : Monotone F) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b)) (w : σ → ℝ) (f : σ → R)
    (hf : ∀ v, f v ∈ F (w v)) (Q : _root_.MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : _root_.MvPolynomial.aeval f Q ∈ F γ := by
  have hPowMem (v : σ) (k : ℕ) : f v ^ k ∈ F (k * w v) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v by push_cast; ring]
      exact hmul _ _ _ _ ih (hf v)
  have hMonomialMem (m : σ →₀ ℕ) : m.prod (fun v k ↦ f v ^ k) ∈ F (Finsupp.weight w m) := by
    induction m using Finsupp.induction with
    | zero => simpa using h1
    | single_add v k m _ _ ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k ↦ f x ^ k) (pow_zero _), map_add,
        Finsupp.weight_single, nsmul_eq_mul]
      exact hmul _ _ _ _ (hPowMem v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [_root_.MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (hMonomialMem m))

end ArithBounds.WeightedFiltration2
