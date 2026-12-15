/- Reading edition
Shows that, for a monotone chain of rational subspaces and a convolution kernel with
nonzero leading term, convolved vectors lie in the chain exactly when the original vectors
do.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Field.Rat

@[expose] public section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.TriangularConvolution

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem conv_mem_iff_mem (P : ℕ → Submodule ℚ W) (hP : Monotone P) (c : ℕ → ℚ) (hc : c 0 ≠ 0)
    (w : ℕ → W) (N : ℕ) :
    (∀ n < N, ∑ q ∈ Finset.range (n + 1), c q • w (n - q) ∈ P n) ↔ ∀ n < N, w n ∈ P n := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hs := h n hn
      rw [Finset.sum_range_succ', Nat.sub_zero] at hs
      have hSumMem : ∑ q ∈ Finset.range n, c (q + 1) • w (n - (q + 1)) ∈ P n :=
        Submodule.sum_mem _ fun q hq => by
          have hq' := Finset.mem_range.mp hq
          exact Submodule.smul_mem _ _
            (hP (Nat.sub_le n (q + 1)) (ih (n - (q + 1)) (by omega) (by omega)))
      have h0 : c 0 • w n ∈ P n := by
        have := Submodule.sub_mem _ hs hSumMem
        rwa [add_sub_cancel_left] at this
      exact (Submodule.smul_mem_iff _ hc).mp h0
  · intro h n hn
    exact Submodule.sum_mem _ fun q hq =>
      Submodule.smul_mem _ _ (hP (Nat.sub_le n q) (h (n - q) (by omega)))

end ZetaTheory.Probabilistic.NodeDegreeBounds.TriangularConvolution
