/- Reading edition
Defines place-wise maximum norms, projective and affine logarithmic heights over a number
field, and a complexity measure combining form heights, discriminant and norms of chosen
finite places.
-/

import Mathlib

section

noncomputable section
namespace ArithmeticCore.Geometry3.Minkowski
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm2 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm2 (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeMultiplicativeHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm2 v x

def absoluteLogProjectiveHeight (x : Fin n → K) : ℝ := Real.log (relativeMultiplicativeHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight2 (l : Fin n → K) : ℝ := absoluteLogProjectiveHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight2 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight2 (L r)

def placesNormProduct (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def subspaceHeightParameter {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight2 L + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T)

end ArithmeticCore.Geometry3.Minkowski
