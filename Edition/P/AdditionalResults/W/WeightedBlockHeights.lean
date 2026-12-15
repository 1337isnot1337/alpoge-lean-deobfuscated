/- Reading edition
Defines small integer polynomials that are weighted homogeneous with respect to a block
labelling and have bounded degree and coefficients, plus the logarithmic height of each
coordinate block.
-/

import Mathlib

section

namespace WeightedHeightBounds

open NumberField Height MvPolynomial Module

def Small2 {ι B : Type} [DecidableEq B] (β : ι → B) (n : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) ∧ G.totalDegree ≤ n ∧
    ∀ α, (G.coeff α).natAbs ≤ n

noncomputable def blockLogHeight {ι B F : Type} [Field F] [NumberField F] (β : ι → B) (x : ι → F)
    (b : B) : ℝ :=
  logHeight fun l : {l // β l = b} => x l

end WeightedHeightBounds
