/- Reading edition
Defines the index equivalence between pairs and a flat range, the connection matrix of
coefficients of X powers times node polynomial powers, and a binomial shift matrix.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic ZetaTheory.Probabilistic.NodeDegreeBounds

variable {k : ℕ} (node : Fin k → ℤ)

def pairIndexEquiv (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := finProdFinEquiv

def nodePowerBasisMatrix (R : ℕ) : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℤ :=
  Matrix.of fun n idx => (Polynomial.X ^ (idx.2 : ℕ) * nodePoly2 node ^ (idx.1 : ℕ)).coeff n

def taylorMatrix (c : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  Matrix.of fun m n => c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ)


end ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis
