/- Reading edition
Defines cyclically ordered binomial matrices, their initial row truncations and individual
rows, and the jet subspaces satisfying the corresponding linear constraints.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.I.IntegralTorsionAndLeftInverses

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def cyclicNodeIndex (c : Fin k) (n : ℕ) : Fin k :=
  ⟨(n + c) % k, Nat.mod_lt _ (by have := F.two_le; omega)⟩

def binomialRowFactor (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.radius8))) (Fin (2 * F.radius8) × Fin k) ℚ :=
  Matrix.of fun n rowIndex => (-1 : ℚ) ^ ((n : ℕ) / k) * ((2 * F.radius8 - rowIndex.1 + ((n : ℕ) / k) - 1).choose (((n : ℕ) / k)) : ℚ) *
    (F.u a (F.cyclicNodeIndex c n) rowIndex.2 : ℚ) ^ (-((2 * F.radius8 - rowIndex.1 + ((n : ℕ) / k) : ℕ) : ℤ))

def binomialPrefixMatrix (a : ℕ) (c : Fin k) (n : ℕ) : Matrix (Fin (k * (2 * F.radius8))) (Fin (2 * F.radius8) × Fin k) ℚ :=
  Matrix.of fun m rowIndex => if (m : ℕ) < n then F.binomialRowFactor a c m rowIndex else 0

def binomialSingleRow (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.radius8))) : Matrix Unit (Fin (2 * F.radius8) × Fin k) ℚ :=
  Matrix.of fun _ rowIndex => F.binomialRowFactor a c n rowIndex

def restrictedKernel (a : ℕ) (c : Fin k) (n : ℕ) : A.M.Sub (Fin (2 * F.radius8) × Fin k) :=
  F.S ⊓ SubmoduleModel.Sub.comap2 (F.binomialPrefixMatrix a c n) ⊥

def shiftedNodeLinearPoly (a : ℕ) (c : Fin k) (m : ℕ) : ℚ[X] :=
  Polynomial.C (a : ℚ) * Polynomial.X - Polynomial.C ((a : ℚ) * F.node (F.cyclicNodeIndex c m) + 1)

def extendedDegree (a : ℕ) : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (2 * F.radius8) × Fin k) ℚ :=
  diagonal fun rowIndex => (a : ℚ) ^ (-((2 * F.radius8 - rowIndex.1 : ℕ) : ℤ))

def rationalShiftedPoint (a : ℕ) (w : Fin k) : ℚ × ℚ := (((F.point2 a w).1 : ℚ), ((F.point2 a w).2 : ℚ))

end UniformNodeData

end ZetaTheory.Probabilistic
