/- Reading edition
Defines the three-place weights and kernel, its bivariate polynomial power matrix and
inverse quadratic form value, binomial shift and reversal matrices for each place, and
integer grid lifts. Two archive names mislead. The constant hPowLe34 is the number
4/25, not a hypothesis. IsQuadraticBound returns the quadratic form value, not a bound
or a predicate. The short names ev, la and sd are a grid step count, a place scale and
a matrix entry scale.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ZetaTheory.Filter

def A : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

def complementWeight (v : Fin 3) : ℝ := 1 - A v

def indicatorWeight : ℝ := (∑ v, complementWeight v * Real.log (complementWeight v) - ∑ v, A v * Real.log (A v)) / 2

def ev (x : ℝ) (v : Fin 3) : ℤ := 1 + ∑ v' ∈ Finset.univ.erase v, ⌊A v' / x⌋

def extendedDegree (x : ℝ) : ℝ := max 0 (x - ∑ v, |complementWeight v - (ev x v : ℝ) * x|) / 2

def tetrahedralNumber (r : ℕ) : ℕ := (r + 2).choose 3

def nodeOfIndex2 : Fin 3 → Option ℤ := ![some (-1), some (-2), none]

def kernelConst : ℝ := 14 / 25

def offDiagBlock : ℝ := 6 / 25

def hPowLe34 : ℝ := 4 / 25

def bilinearKernel (σ τ : ℝ) : ℝ := kernelConst + offDiagBlock * (σ + τ) + hPowLe34 * σ * τ

def det : ℝ := kernelConst * hPowLe34 - offDiagBlock ^ 2

def la (v : Fin 3) : ℝ := Real.sqrt (complementWeight v * A v)

def normalizedLinearPoly (v : Fin 3) : ℝ[X] :=
  match nodeOfIndex2 v with
  | some t => Polynomial.C ((kernelConst + offDiagBlock * t) / la v) + Polynomial.C ((offDiagBlock + hPowLe34 * t) / la v) * X
  | none => Polynomial.C (offDiagBlock / la v) + Polynomial.C (hPowLe34 / la v) * X

def orthogonalLinearPoly (v : Fin 3) : ℝ[X] :=
  match nodeOfIndex2 v with
  | some t => Polynomial.C (Real.sqrt det / la v) * (X - Polynomial.C (t : ℝ))
  | none => Polynomial.C (Real.sqrt det / la v)

def kernelBivarPoly : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C kernelConst + Polynomial.C offDiagBlock * (X : ℝ[X])) +
    Polynomial.C (Polynomial.C offDiagBlock + Polynomial.C hPowLe34 * (X : ℝ[X])) * (X : Polynomial (Polynomial ℝ))

def kernelPowerMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j => ((kernelBivarPoly ^ r).coeff j).coeff i

def weightedPowerCoeffMatrix (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k l => (Polynomial.C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * normalizedLinearPoly v ^ (r - (l : ℕ)) *
    orthogonalLinearPoly v ^ (l : ℕ)).coeff k

def sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : ℝ :=
  Real.sqrt ((r.choose l : ℕ) : ℝ) * la v ^ (r - (l : ℕ)) * (Real.sqrt det / la v) ^ (l : ℕ)

def IsQuadraticBound (r : ℕ) (y : Fin (r + 1) → ℝ) : ℝ := y ⬝ᵥ ((kernelPowerMatrix r)⁻¹ *ᵥ y)

def binomialShiftMatrix {R : Type*} [CommRing R] (r : ℕ) (t : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * t ^ ((l : ℕ) - i)

def placeTransformMatrix {R : Type*} [CommRing R] (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  match nodeOfIndex2 v with
  | some t => binomialShiftMatrix r (t : R)
  | none => fun i j => if j = Fin.rev i then 1 else 0

def transformVec {R : Type*} [CommRing R] {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  placeTransformMatrix r v *ᵥ Z

def liftResidueArray {κ r N : ℕ} (Y : Fin κ → Fin (r + 1) → ℤ) (Ξ : Fin κ → Fin (r + 1) → ZMod N) :
    Fin κ → Fin (r + 1) → ℤ :=
  fun k l => (N : ℤ) * Y k l + ((Ξ k l).val : ℤ)

end ZetaTheory.Filter
