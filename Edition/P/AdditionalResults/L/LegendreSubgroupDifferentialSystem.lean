/- Reading edition
Defines Legendre curves, subgroup polynomials, a normalized cubic, and a five-variable
differential system, then computes the derivation on each coordinate.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds

open Polynomial WeierstrassCurve.Affine

noncomputable section

section AlgebraicCurveData

variable {SampleDomain : Type*} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain]

def f (l : SampleDomain) : SampleDomain[X] := X * (X - 1) * (X - Polynomial.C l)

def alpha_vanishes_on_grade_two (l : SampleDomain) : SampleDomain := -(1 + l)

def CellSide (l : SampleDomain) : WeierstrassCurve SampleDomain := { a₁ := 0, a₂ := alpha_vanishes_on_grade_two l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero SampleDomain] [DecidableEq SampleDomain] in
theorem legendre_nonsingular_origin {l : SampleDomain} (hl : l ≠ 0) : (CellSide l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, CellSide], Or.inl ?_⟩
  simpa [CellSide] using hl

def falseTaggedIndex (l : SampleDomain) (hl : l ≠ 0) : (CellSide l).toAffine.Point := .some 0 0 (legendre_nonsingular_origin hl)

def xc {W : WeierstrassCurve.Affine SampleDomain} : W.Point → SampleDomain
  | .zero => 0
  | .some x _ _ => x

variable (l : SampleDomain) (C : AddSubgroup (CellSide l).toAffine.Point)

abbrev nonzeroSubgroupPoints : Set (CellSide l).toAffine.Point := (C : Set (CellSide l).toAffine.Point) \ {0}

def ord2 : ℕ := Nat.card C

def hStab2 : SampleDomain := ∑ᶠ T ∈ nonzeroSubgroupPoints l C, xc T

def sf : SampleDomain := ∑ᶠ T ∈ nonzeroSubgroupPoints l C, (f l).eval (xc T)

def Lower2 : SampleDomain[X] := ∏ᶠ T ∈ nonzeroSubgroupPoints l C, (X - Polynomial.C (xc T))

def ratFuncDerivative (z : RatFunc SampleDomain) : RatFunc SampleDomain :=
  algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom) ^ 2

def logBalancedWordCount : RatFunc SampleDomain :=
  algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (Lower2 l C)) /
    ((ord2 l C : RatFunc SampleDomain) * algebraMap SampleDomain[X] (RatFunc SampleDomain) (Lower2 l C))

def M (z : RatFunc SampleDomain) : RatFunc SampleDomain :=
  algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (f l)) * z +
    2 * algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) * ratFuncDerivative z

def zilber_pink_main : SampleDomain := ∑ᶠ T ∈ nonzeroSubgroupPoints l C, (derivative (f l)).eval (xc T)

def special_closure_of_analytic_curve : SampleDomain :=
  ∑ᶠ T ∈ nonzeroSubgroupPoints l C, (2 * (f l).eval (xc T) + xc T * (derivative (f l)).eval (xc T))

def g : SampleDomain[X] :=
  X ^ 3 + Polynomial.C (alpha_vanishes_on_grade_two l) * X ^ 2 + Polynomial.C (l - 5 * zilber_pink_main l C) * X +
    Polynomial.C (-4 * alpha_vanishes_on_grade_two l * zilber_pink_main l C - 7 * special_closure_of_analytic_curve l C)

def hFiberDistSq : SampleDomain[X] :=
  (g l C).comp (Polynomial.C (ord2 l C : SampleDomain) * X - Polynomial.C (alpha_vanishes_on_grade_two l / 3)) *
    Polynomial.C (1 / (ord2 l C : SampleDomain) ^ 3)

def Q : SampleDomain := (alpha_vanishes_on_grade_two l ^ 2 - 3 * (l - 5 * zilber_pink_main l C)) / (9 * (ord2 l C : SampleDomain) ^ 2)

def R : SampleDomain :=
  (2 * alpha_vanishes_on_grade_two l ^ 3 / 27 - alpha_vanishes_on_grade_two l * (l - 5 * zilber_pink_main l C) / 3 + (-4 * alpha_vanishes_on_grade_two l * zilber_pink_main l C - 7 * special_closure_of_analytic_curve l C)) /
    (2 * (ord2 l C : SampleDomain) ^ 3)

def p : SampleDomain := (alpha_vanishes_on_grade_two l / 3 - hStab2 l C) / (ord2 l C : SampleDomain)

def P : SampleDomain := p l C + l

def a : SampleDomain := 1 / (2 * l * (l - 1))

def isVector_sum_elim : Fin 5 → SampleDomain := ![l, a l, P l C, Q l C, R l C]

theorem normalized_cubic_eq (hn : (ord2 l C : SampleDomain) ≠ 0) :
    hFiberDistSq l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite SampleDomain := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [hFiberDistSq, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero SampleDomain] [DecidableEq SampleDomain] in
theorem rat_func_derivative_algebraMap (q : SampleDomain[X]) :
    ratFuncDerivative (algebraMap SampleDomain[X] (RatFunc SampleDomain) q) = algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative q) := by
  simp [ratFuncDerivative, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end AlgebraicCurveData

section Ring

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev FiveVarPoly : Type _ := MvPolynomial (Fin 5) k

abbrev Y : Type := FiveVarPoly ℤ

def lambdaVar : FiveVarPoly k := X 0
def aVar : FiveVarPoly k := X 1
def pVar : FiveVarPoly k := X 2
def qVar : FiveVarPoly k := X 3
def rVar : FiveVarPoly k := X 4

def e : Derivation k (FiveVarPoly k) (FiveVarPoly k) :=
  (pVar k ^ 2 - qVar k) • pderiv 2 + (4 * (pVar k * qVar k - rVar k)) • pderiv 3 +
    (6 * (pVar k * rVar k - qVar k ^ 2)) • pderiv 4

def h : Derivation k (FiveVarPoly k) (FiveVarPoly k) :=
  (2 * pVar k) • pderiv 2 + (4 * qVar k) • pderiv 3 + (6 * rVar k) • pderiv 4

def thetaPowerProducts : Derivation k (FiveVarPoly k) (FiveVarPoly k) := pderiv 2

def hFixedCone : FiveVarPoly k := aVar k * lambdaVar k * (lambdaVar k - 1)

def D : Derivation k (FiveVarPoly k) (FiveVarPoly k) :=
  pderiv 0 - (2 * aVar k ^ 2 * (2 * lambdaVar k - 1)) • pderiv 1 + aVar k • e k + hFixedCone k • thetaPowerProducts k

def hrZeroCond : FiveVarPoly k := 2 * lambdaVar k * (lambdaVar k - 1) * aVar k - 1

def HasSecondDerivAtZero : FiveVarPoly k := qVar k ^ 3 - rVar k ^ 2

def Good {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (hrZeroCond ℤ) = 0 ∧ aeval y (HasSecondDerivAtZero ℤ) ≠ 0

theorem D_lambdaVar : D k (lambdaVar k) = 1 := by
  simp [D, e, thetaPowerProducts, hFixedCone, lambdaVar, aVar, pVar, qVar, rVar, pderiv_X]

theorem D_aVar : D k (aVar k) = -(2 * aVar k ^ 2 * (2 * lambdaVar k - 1)) := by
  simp [D, e, thetaPowerProducts, hFixedCone, lambdaVar, aVar, pVar, qVar, rVar, pderiv_X]

theorem D_pVar : D k (pVar k) = aVar k * (pVar k ^ 2 - qVar k) + hFixedCone k := by
  simp [D, e, thetaPowerProducts, lambdaVar, aVar, pVar, qVar, rVar, pderiv_X]

theorem D_qVar : D k (qVar k) = aVar k * (4 * (pVar k * qVar k - rVar k)) := by
  simp [D, e, thetaPowerProducts, hFixedCone, lambdaVar, aVar, pVar, qVar, rVar, pderiv_X]

theorem D_rVar : D k (rVar k) = aVar k * (6 * (pVar k * rVar k - qVar k ^ 2)) := by
  simp [D, e, thetaPowerProducts, hFixedCone, lambdaVar, aVar, pVar, qVar, rVar, pderiv_X]

end Ring

end

end CyclicIsogenyBounds
