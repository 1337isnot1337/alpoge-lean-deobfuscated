/- Reading edition
Defines place-wise maximum norms and a multiplicative height from infinite and finite places. It
also defines the absolute log projective height, the height of a form from the pair (1, l), the
largest form height in a list, and a parameter combining that list height, the discriminant and
chosen finite-place norms. No affine height is defined. The namespace names `Geometry3` and
`Minkowski` state no geometry or Minkowski result.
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
