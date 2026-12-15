/- Reading edition
Defines integral support data with distinct integer nodes and a common positive radius,
together with node polynomials, valuation weights and a jet interpolation matrix.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.S.SaturatedFiltrationInvariants

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

def shear6 (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -c; 0, 1]

structure UniformNodeData (A : ArithmeticModel) (k : ℕ) where
  E : IntegralSupportData A k
  node : Fin k → ℤ
  inj : Function.Injective node
  mappedLift_eq : ∀ v, E.mappedLift v = shear6 (node v)
  radius8 : ℕ
  one_le_radius : 1 ≤ radius8
  radius_eq : ∀ v, E.R v = radius8
  two_le : 2 ≤ k

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def point2 (a : ℕ) (w : Fin k) : ℤ × ℤ := ((a : ℤ) * F.node w + 1, a)

def u (a : ℕ) (w v : Fin k) : ℤ := (a : ℤ) * (F.node w - F.node v) + 1

def nodePolyExcept2 (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (F.node w))

def nodePoly3 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (F.node w))

def nodePolyExceptEval (v : Fin k) : ℤ := (F.nodePolyExcept2 v).eval (F.node v)

def localNodeWeight (v : Fin k) : ℝ := Real.log |(F.nodePolyExceptEval v : ℝ)|

def localLogNodeWeight (v : Fin k) (ℓ : Nat.Primes) : ℝ := padicValInt ℓ (F.nodePolyExceptEval v) * Real.log ℓ

def S : A.M.Sub (Fin (2 * F.radius8) × Fin k) := SubmoduleModel.Sub.stack fun v => jetStepSpace (F.E.z v) F.radius8

def nodeInterpolationMatrix : Matrix (Fin (k * (2 * F.radius8))) (Fin (2 * F.radius8) × Fin k) ℤ :=
  Matrix.of fun n nodeIndex => ((Polynomial.X - Polynomial.C (F.node nodeIndex.2)) ^ (nodeIndex.1 : ℕ) * F.nodePolyExcept2 nodeIndex.2 ^ (2 * F.radius8)).coeff n

def gramDefect : ℝ :=
  (1 - 1 / (k : ℝ)) * ∑ v, pairing2 (F.E.z v) (F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)) -
    (1 - 1 / (2 * k : ℝ)) * F.E.supportFiltration.genericInner F.E.supportFiltration + 1 / 2 * ∑ v, norm2 (F.E.z v) ^ 2

def nodeFiltrationAtRadius (v : Fin k) : A.M.F := (F.E.z v).translate2 F.radius8

end UniformNodeData

end ZetaTheory.Probabilistic
