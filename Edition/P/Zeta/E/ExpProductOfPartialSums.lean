/- Reading edition
Proves that for a summable function on pairs, the product over the first coordinate of
exponentials of inner sums converges to the exponential of the total sum.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace ZetaTheory.LocalFactors

open Complex

theorem hasProd_exp_partial_tsum {α : Type} (f : α × ℕ → ℂ) (hf : Summable f) :
    HasProd (fun a => Complex.exp (∑' j, f (a, j))) (Complex.exp (∑' x, f x)) := by
  exact (hf.hasSum.prod_fiberwise fun a => (hf.prod_factor a).hasSum).cexp

end ZetaTheory.LocalFactors
