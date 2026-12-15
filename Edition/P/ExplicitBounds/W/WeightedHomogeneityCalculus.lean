/- Reading edition
Proves closure of weighted homogeneity under subtraction, negation and finite sums, and
determines the degree shift under partial differentiation.
-/

import Mathlib

namespace ArithBounds

variable {R σ : Type} [CommRing R]

theorem isWeightedHomogeneous_intCast_weights_iff (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw (d : σ →₀ ℕ) : Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

theorem isWeightedHomogeneous_sub {M : Type} [AddCommMonoid M] {w : σ → M}
    {φ ψ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m)
    (hψ : ψ.IsWeightedHomogeneous w m) : (φ - ψ).IsWeightedHomogeneous w m :=
  hφ.sub hψ

theorem isWeightedHomogeneous_neg {M : Type} [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) :
    (-φ).IsWeightedHomogeneous w m :=
  hφ.neg

theorem isWeightedHomogeneous_sum {M : Type} [AddCommMonoid M] {w : σ → M} {ι : Type}
    (s : Finset ι) (φ : ι → MvPolynomial σ R) {m : M}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m :=
  MvPolynomial.IsWeightedHomogeneous.sum s φ m h

theorem isWeightedHomogeneous_pderiv {w : σ → ℤ} {φ : MvPolynomial σ R} {n : ℤ}
    (h : φ.IsWeightedHomogeneous w n) (i : σ) :
    (MvPolynomial.pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hw := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at hw
  omega

end ArithBounds
