/- Reading edition
Defines coefficient height sums and formulates uniform and computable height bounds for
weighted polynomial equations, superelliptic equations and smooth plane curves over number
fields.
-/

import Mathlib
import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial

abbrev hFLe3 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure CoordDual (a N : ℕ) (G : (hFLe3 F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def upper_companion (G H : (hFLe3 F)[X]) : hFLe3 F := Algebra.norm (hFLe3 F) (AdjoinRoot.mk G H)

def coordWeight (i : Fin 2) (G : (hFLe3 F)[X]) : (hFLe3 F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def weightedDirectionalDerivative (G : (hFLe3 F)[X]) (α β : F) (lam : hFLe3 F) : (hFLe3 F)[X] :=
  C (MvPolynomial.C α) * coordWeight 0 G + C (MvPolynomial.C β) * coordWeight 1 G + C lam * derivative G

structure Data2 (a N : ℕ) (G : (hFLe3 F)[X]) (α β : F) (lam : hFLe3 F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : CoordDual a N G
  hLamLowerBound : lam.IsHomogeneous (a - 1)
  exists_torsion_mul_eval_ne_zero : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : hFLe3 F, h ∣ upper_companion G (derivative G) → h ∣ upper_companion G (weightedDirectionalDerivative G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def ProjectiveSmoothnessCondition (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticDegreeCondition (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section CoefficientHeights
variable {F : Type} [Field F] [NumberField F]
def sourceHP {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, StatementData.ht (P.coeff m)
def nestedCoeffHeightSum (G : (hFLe3 F)[X]) : ℝ := ∑ i ∈ G.support, sourceHP (G.coeff i)
def sourceHU (f : F[X]) : ℝ := ∑ i ∈ f.support, StatementData.ht (f.coeff i)
end CoefficientHeights

def weightedCurveHeightBound (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (hFLe3 F)[X]) (α β : F) (lam : hFLe3 F), Data2 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        StatementData.ht t ≤ A * (1 + nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β + sourceHP lam + Real.log |(discr F : ℝ)|)

def weightedCurveHeightBoundExists : Prop := ∀ a N d : ℕ, ∃ A : ℝ, weightedCurveHeightBound a N d A

def CoordinateUpdateGramBound (boundFn3 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, weightedCurveHeightBound a N d (boundFn3 a N d)

def computableWeightedCurveHeightBound : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ CoordinateUpdateGramBound A

def superellipticHeightBound (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      StatementData.ht t ≤ A * (1 + sourceHU f + Real.log |(discr F : ℝ)|)

def superellipticHeightBoundExists : Prop := ∀ N m d : ℕ, SuperellipticDegreeCondition N m → ∃ A : ℝ, superellipticHeightBound N m d A

def superellipticHeightBoundFamily (boundFn3 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, SuperellipticDegreeCondition N m → superellipticHeightBound N m d (boundFn3 N m d)

def computableSuperellipticHeightBound : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ superellipticHeightBoundFamily A

def planeCurveHeightBound3 (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, ProjectiveSmoothnessCondition N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → StatementData.ht (P j / P i) ≤ A * (1 + sourceHP G + Real.log |(discr F : ℝ)|)

def planeCurveHeightBoundExists : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, planeCurveHeightBound3 N d A

def planeCurveHeightBoundFamily (boundFn3 : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → planeCurveHeightBound3 N d (boundFn3 N d)

def computablePlaneCurveHeightBound : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ planeCurveHeightBoundFamily A

end ArithmeticCore.D
